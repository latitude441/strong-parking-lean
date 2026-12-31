# Specification audit: the definitions

This file compares the definitions behind the theorems with the definitions of the paper and of the literature. It is a reading of definitions. It does not check proofs; Lean
does that. The test examples are stated here and are not run in Lean. `CORRESPONDENCE.md` compares the theorems with the printed text.

The definitions are quoted from `Library/` and `StrongParking/OpenCase.lean`, and `Statements.lean` uses them. `Challenge.lean` writes out the definitions for Theorems 1.1 to 1.7 and 12.9 and Corollary 12.10 again, from Mathlib only, under the
names of the table below. `Solution.lean` proves the theorems for the definitions of `Challenge.lean`.

## 1. Result

Each definition has one of three marks.

- **SAME**: the formal definition is the printed one, clause by clause.
- **SAME WITH A CONVENTION**: the formal definition gives the same object, but the reader must know a choice that the formal text makes.
- **DIFFERS**: the formal definition is a different object from the printed one. No definition of this paper has this mark.

| No. | Definition | Mark | What to know | In `Challenge.lean` |
|---|---|---|---|---|
| 1 | Real reflection group | SAME | reducible groups and the zero space are excluded | `IsRealReflectionGroup` |
| 2 | Complex reflection group | SAME | the trivial group is excluded by one clause | `IsComplexReflectionGroup` |
| 3 | Condition (D) and the number h | SAME WITH A CONVENTION | an existence form; sorted lists are not asked | `SatisfiesD`, `IsDegrees`, `IsCodegrees`, `IsDuality` |
| 4 | Coxeter element | SAME WITH A CONVENTION | roots of length 1; h is the order of c | `IsCoxeterElement` |
| 5 | Regular eigenvector | SAME | two forms, equal by the theorem of Steinberg | `HasEigenvalue` (an eigenvector only) |
| 6 | Reflection length | SAME WITH A CONVENTION | a value is fixed also where the length does not exist | `realLength`, `length` |
| 7 | Coset of the stabilizer of a fixed space | SAME | a coset is stored as a set of elements | `realCoset`, `coset` |
| 8 | Parking functions Park_c(k) | SAME WITH A CONVENTION | three length conditions; k is written m + 1 | `realPark`, `Park` |
| 9 | Rotation g on Park_c(k), and the action of W | SAME WITH A CONVENTION | one form is correct only on Park_c(k) | `rot`, `leftAct` |
| 10 | Chains of cosets | SAME | the bijection with Park_c(k) is a theorem | - |
| 11 | Parking system | SAME | the coordinates are those of the matrices | `IsRealSystem`, `IsSystem` |
| 12 | Reduced system | SAME | two forms, proved equal | `Reduced` |
| 13 | Zariski open set | SAME | the empty set is open; "non-empty" is a separate clause | `ZariskiOpen` |
| 14 | Vertex and unitary degree | SAME WITH A CONVENTION | the fixed space is tested on reflections | `Vertex`, `UnitaryDegree` |
| 15 | Invariant values and normal separation | SAME WITH A CONVENTION | existence of the invariant and field used in the proof | `Theorem_12_9_invariantValues`, `Theorem_12_9_normalSeparation`, `Scalars`, `Column` |
| 16 | Two unitary degrees | SAME | membership and coprimality for both degrees, with the strict bound on their multiple | `Theorem_12_9` |
| 17 | The group Π_Z, with δ_∞ and δ_z | SAME WITH A CONVENTION | deck transformations of a universal covering, as in Section 6.2; the introduction names the fundamental group | `IsUniversalCovering`, `farOut`, `IsEnd`, `IsLargeCircle`, `IsSmallCircle` |
| 18 | Roots of a point s, the normalized lift and ρ_s | SAME WITH A CONVENTION | a point (R, φ) is written w = log R + iφ | `quotientMap`, `discriminant`, `IsRootOf`, `pointsWithRootsIn`, `IsNormalizedLift`, `HasMonodromy` |
| 19 | The constructed maps Φ and the action of W x C_(kh) | SAME WITH A CONVENTION | C_(kh) is ℤ/(kh); a value is fixed also outside Park_c(k) | `IsConstructedFrom`, `IsConstructed`, `actV`, `actPark`, `fixedSpace`, `IsRestriction`, `fibre` |

This reading found no hidden hypothesis that makes a printed theorem weaker.

## 2. How to read the Lean text

- `W : Subgroup (GL (Fin n) ℂ)` means: W is a group of invertible complex n x n matrices. `mat w` is the matrix of w, and `mat w *ᵥ x` is the matrix times the vector x.
- `Fin n` is the list of indices 0, 1, ..., n - 1. So the printed index 1 is the formal index 0.
- `MvPolynomial (Fin n) ℂ` is the ring of polynomials in n variables. `eval x p` is the value p(x), and `pderiv j p` is a partial derivative.
- `Set.BijOn f A B` means: f maps A one to one onto B.
- `structure ... : Prop` is a list of conditions. All of them must hold.
- `if ... then ... else ...` gives a value for each input. A function in Lean has a value for each input, also where the printed function is not defined. Such a value is called a junk value. This audit names each one that can be met.
- `Classical.epsilon` means "some element with this property, if there is one".
- In the paper the parameter k is at least 1. In Lean k is often written `m + 1` with m = 0, 1, 2, ....

## 3. Groups

### No. 1. Real reflection group. SAME

Standard definition: a finite group of isometries of a real Euclidean space V, not 0, that is generated by orthogonal reflections and keeps no subspace other than 0 and V.

`Library/Noncrossing/ReflectionLength.lean`:

```lean
/-- `g` is the orthogonal reflection in the hyperplane orthogonal to `a`. -/
def IsReflIn (a : V) (g : V ≃ₗᵢ[ℝ] V) : Prop := a ≠ 0 ∧ ∀ x, g x = x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a
```
`Library/Noncrossing/ReflectionLength.lean`:

```lean
def IsRefl (g : V ≃ₗᵢ[ℝ] V) : Prop := ∃ a, IsReflIn a g
```
`Library/Noncrossing/ReflectionLength.lean`:

```lean
/-- Finite irreducible real reflection group. -/
structure IsFinIrrRefl (W : Subgroup (V ≃ₗᵢ[ℝ] V)) : Prop where
  fin : Finite W
  gen : Subgroup.closure {g | g ∈ W ∧ IsRefl g} = W
  nontriv : Nontrivial V
  irr : ∀ E : Submodule ℝ V, (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤
```

Comparison. The four conditions are the four standard ones. The vector `a` of a reflection is not 0, by its first condition. No junk value.

Excluded cases: reducible groups, and the space 0. The paper excludes them also.

Test example. V = ℝ, W = {1, -1}: all four conditions hold. V = ℝ², W = {1, -1}: -1 is not a reflection of ℝ², so the second condition fails.

### No. 2. Complex reflection group. SAME

Standard definition: a finite irreducible group of complex matrices that is generated by elements r with rank(1 - r) = 1, not the trivial group.

`Library/ComplexReflection/Groups.lean`:

```lean
/-- a finite irreducible group of complex matrices, not trivial -/
structure IsFinIrr (W : Subgroup (GL (Fin n) ℂ)) : Prop where
  finite : Finite W
  irr : ∀ U : Submodule ℂ (Fin n → ℂ), (∀ w : W, ∀ x ∈ U, mat w *ᵥ x ∈ U) → U = ⊥ ∨ U = ⊤
  nontriv : ∃ w : W, w ≠ 1
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- `w` is a complex reflection: `1 - w` has rank one -/
def IsRefl (w : W) : Prop := (1 - mat w).rank = 1
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- a finite irreducible complex reflection group, not trivial -/
structure IsCRG (W : Subgroup (GL (Fin n) ℂ)) : Prop extends IsFinIrr W where
  gen : Subgroup.closure {r : W | IsRefl r} = ⊤
```

Comparison. In print a reflection has finite order. In Lean this clause is absent, because each element of a finite group has finite order. For n = 0 the group is trivial, so the condition `nontriv` excludes n = 0.

Some theorems ask only for `IsFinIrr` (without "generated by reflections") together with condition (D). This hypothesis is weaker, so those theorems are not weaker than the print.

Test example. n = 1, W = {1, i, -1, -i}: this is a complex reflection group, and 1 - i has rank 1. W = {1} fails at the condition `nontriv`.

### No. 3. Condition (D) and the number h. SAME WITH A CONVENTION

Printed definition: let d_1 ≤ ... ≤ d_n be the degrees and d*_1 ≥ ... ≥ d*_n the codegrees. Condition (D) is d_i + d*_i = h for all i, with h = d_n.

`Library/ComplexReflection/Groups.lean`:

```lean
/-- `f` is a system of basic invariants of degrees `d` -/
structure BasicInv (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) : Prop where
  hom : ∀ i, (f i).IsHomogeneous (d i)
  inv : ∀ i (w : W) x, eval (mat w *ᵥ x) (f i) = eval x (f i)
  gen : ∀ p : MvPolynomial (Fin n) ℂ, (∀ (w : W) x, eval (mat w *ᵥ x) p = eval x p) → ∃ q : MvPolynomial (Fin n) ℂ, p = aeval f q
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- the polynomial field `F` is equivariant: `F(w x) = w F(x)` -/
def IsEquiv (W : Subgroup (GL (Fin n) ℂ)) (F : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (w : W) x, (fun s => eval (mat w *ᵥ x) (F s)) = mat w *ᵥ fun s => eval x (F s)
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- `θ` is a system of basic equivariant fields of codegrees `ds`: the coefficients of `θ j` have the degree `ds j + 1` -/
structure BasicFields (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) (θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (ds : Fin n → ℕ) : Prop where
  hom : ∀ j s, (θ j s).IsHomogeneous (ds j + 1)
  equiv : ∀ j, IsEquiv W (θ j)
  gen : ∀ F, IsEquiv W F → ∃ a : Fin n → MvPolynomial (Fin n) ℂ, ∀ s, F s = ∑ j, aeval f (a j) * θ j s
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- the duality `d_i + d*_i = h` of the degrees and the codegrees -/
def IsDuality (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) : Prop :=
  ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds ∧ ∀ i, d i + ds i = h
```

Comparison. Conventions:

1. The Lean text says: there are basic invariants and basic fields whose degrees and codegrees add to h in some order. It does not ask for sorted lists. If the sums are constant for one order, the largest degree is with the smallest codegree, so sorted lists give the same sums. The theorem `duality_iff_lists` in the same file proves that the condition depends only on the two lists up to order.
2. The Lean text does not say that the n invariants are algebraically independent. This is automatic. The ring of invariants of a finite group on ℂⁿ has dimension n, so n generators have no relation.
3. The equation h = d_n is not a clause. It follows, because the smallest codegree is 0.
4. The codegrees are defined as (degree of the coefficients) - 1 of a basis of the equivariant polynomial fields. This is the usual definition.

The statements use also two forms with all clauses written out: `Setting` (`Library/ParkingSpace/Setting.lean`, sorted degrees and h = d_n as clauses) and `DualData` (`Library/Main/Introduction.lean`, given lists of degrees and codegrees). In `Challenge.lean` the introduction uses `SatisfiesD` and both Theorem 12.9 and Corollary 12.10 use `IsDuality`.

Test example. W the symmetric group on 3 letters: degrees 2, 3, codegrees 1, 0, sums 3, 3, so (D) holds with h = 3. With the second list in the order 0, 1 the sums are 2 and 4. The definition asks for one good order, so it is still true.

### No. 4. Coxeter element. SAME WITH A CONVENTION

Standard definition: a product of all simple reflections, each one time, in any order, for some system of simple roots.

`Library/Noncrossing/ReflectionLength.lean`:

```lean
/-- Coxeter element: a product, in some order, of the simple reflections of a simple system of `W`. -/
def IsCoxeterElt (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c : W) : Prop :=
  ∃ (α : Basis (Fin (finrank ℝ V)) ℝ V) (s : Fin (finrank ℝ V) → W),
    (∀ i, ‖α i‖ = 1) ∧ (∀ i, IsReflIn (α i) (s i : V ≃ₗᵢ[ℝ] V)) ∧
    (∀ i j, i ≠ j → ⟪α i, α j⟫ = -Real.cos (Real.pi / orderOf (s i * s j))) ∧
    Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod
```
`Library/ParkingSpace/CherednikCoxeter.lean`:

```lean
/-- `c` is a Coxeter element of the real group `W`: a product, in some order, of the simple reflections `s_i` of a simple system `a_1, ..., a_n`.
This is the definition `NCCount.IsCoxeterElt` (Library.Noncrossing.ReflectionLength), written for matrices; `real_cox` proves that it gives a Coxeter element in that sense. -/
def IsCoxEl (W : Subgroup (GL (Fin n) ℂ)) (c : W) : Prop :=
  ∃ (a : Fin n → Fin n → ℝ) (s : Fin n → W), LinearIndependent ℝ a ∧ (∀ i, a i ⬝ᵥ a i = 1) ∧
    (∀ i x, mat (s i) *ᵥ x = x - (2 * (NCL.cr (a i) ⬝ᵥ x)) • NCL.cr (a i)) ∧
    (∀ i j, i ≠ j → a i ⬝ᵥ a j = -Real.cos (Real.pi / orderOf (s i * s j))) ∧
    Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod
```

Comparison. The first text is for groups of isometries, the second for groups of matrices. The theorem `real_cox` in `Library/ParkingSpace/CherednikCoxeter.lean` proves that the second gives the first. The converse is not in Lean. Conventions:

1. The simple roots have length 1. Other texts take another length; the reflections do not change.
2. "In any order" is not visible in the text `(List.ofFn s).prod`. It is there, because the list of the simple roots itself can be written in any order.
3. The condition on the inner products is -cos(π/m_ij), with m_ij the order of s_i s_j. This says that the roots are a system of simple roots.
4. In the statements for real groups the number h is `orderOf c`, the order of the Coxeter element. In print h is the largest degree. The two numbers are equal by a classical theorem. This audit did not look for a Lean proof of it.

Test example. W the symmetric group on 3 letters with simple reflections s, t: `st` and `ts` satisfy the definition, and `s` does not. orderOf(st) = 3 = h.

### No. 5. Regular eigenvector. SAME

Printed definition: a vector is regular if it is on no mirror. The element c has a regular eigenvector with the eigenvalue ω^(-k).

`Library/ParkingSpace/Setting.lean`:

```lean
/-- `x` is regular: it lies on no mirror -/
def Regular (W : Subgroup (GL (Fin n) ℂ)) (x : Fin n → ℂ) : Prop := ∀ r : W, IsRefl r → mat r *ᵥ x ≠ x
```
`Library/ParkingSpace/ParkingMap.lean`:

```lean
/-- `c` has a regular eigenvector of eigenvalue `ζ'` -/
def HasReg (W : Subgroup (GL (Fin n) ℂ)) (z : ℂ) (c : W) : Prop := ∃ v : Fin n → ℂ, Regular W v ∧ mat c *ᵥ v = z • v
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- `c` has an eigenvector with trivial stabilizer for the eigenvalue `ζ` -/
def IsRegFor (W : Subgroup (GL (Fin n) ℂ)) (c : W) (ζ : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, (∀ w : W, mat w *ᵥ v = v → w = 1) ∧ mat c *ᵥ v = ζ • v
```

Comparison. The third text asks for a trivial stabilizer. "On no mirror" and "trivial stabilizer" are the same for a complex reflection group (theorem of Steinberg; a theorem of `Library/ParkingSpace/ParkingMap.lean` proves it in this setting). A regular vector is not 0, because the group is not trivial.

The introduction theorem asks only for an eigenvector, not for a regular one (`Galois.IsEig`). For the eigenvalues in question the two are the same (theorem of Springer, used in Lean as `Galois.reg_of_eig`).

Test example. W = {1, -1} on ℂ, c = -1: the vector 1 is regular with the eigenvalue -1 = e^(-2πi/2). For k = 1 and ω = -1 the condition of the paper holds.

## 4. Parking functions

### No. 6. Reflection length. SAME WITH A CONVENTION

Printed definition: the least number of reflections of W whose product is w.

`Library/Noncrossing/ReflectionLength.lean`:

```lean
/-- Reflection length. -/
noncomputable def refLen (g : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl (t : V ≃ₗᵢ[ℝ] V)) ∧ l.prod = g}
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- the reflection length (`⊤` for an element that is not a product of reflections) -/
noncomputable def rlen (w : W) : ℕ∞ := ⨅ l : {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = w}, (l.1.length : ℕ∞)
```

Comparison. The lists contain only reflections in W, and the empty list gives length 0 for the element 1. Convention (junk value): if w is not a product of reflections, the first text gives 0 and the second gives infinity. This case does not occur, because the group is generated by reflections. A theorem that asks only for `IsFinIrr` and (D) meets no such element also: under (D) the group is generated by its reflections (theorem of Shephard and Todd, because the ring of invariants is a polynomial ring).

Test example. In the symmetric group on 4 letters the element (1 2)(3 4) has length 2, and a cycle of 4 letters has length 3.

### No. 7. The coset uW_Fix(v). SAME

Printed definition: Fix(v) = ker(v - 1), W_X is the group of the elements that fix each point of X, and C is a left coset of W_Fix(v_0).

`Library/ComplexReflection/Groups.lean`:

```lean
/-- the coset `u W_X`, `X` the fixed space of `x` -/
def cosetFix (u x : W) : Set W := {g | ∃ t : W, (∀ y : Fin n → ℂ, mat x *ᵥ y = y → mat t *ᵥ y = y) ∧ g = u * t}
```
`Library/Noncrossing/ReflectionLength.lean`:

```lean
/-- The coset `u W_X`, `X = Fix x`. -/
def coset (u x : W) : Set W := {g | ∃ t : W, (∀ v : V, (x : V ≃ₗᵢ[ℝ] V) v = v → (t : V ≃ₗᵢ[ℝ] V) v = v) ∧ g = u * t}
```

Comparison. The text collects the elements u t, where t fixes each vector that x fixes. This is a left coset, stored as a set of elements of W. So two representatives of one coset give one object.

Test example. W the symmetric group on 3 letters. For x = 1 the coset is {u}. For x = s, a reflection, it is {u, us}. For a cycle x of 3 letters it is W.

### No. 8. Parking functions Park_c(k). SAME WITH A CONVENTION

Printed definition: the tuples (C; v_0, ..., v_k) with v_0 v_1 ... v_k = c, the sum of the reflection lengths equal to n, and C a left coset of W_Fix(v_0).

`Library/ComplexReflection/Groups.lean`:

```lean
/-- the parking functions with the reflection length, as in the source -/
def LPark (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = cosetFix u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, rlen (a.2 i) = n}
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- the `k`-noncrossing parking functions: a coset `u W_X`, `X = Fix(v_0)`, and a factorization `c = v_0 v_1 ... v_k` with
`rank(1 - v_0) + ... + rank(1 - v_k) = n` -/
def RPark (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = cosetFix u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, (1 - mat (a.2 i)).rank = n}
```
`Library/Noncrossing/RotationNumbers.lean`:

```lean
/-- Rhoades's noncrossing parking functions of Fuss parameter `k`: a coset `w W_X`, `X = Fix v_0`, and an `ℓ_T`-additive factorization
`c = v_0 v_1 ... v_k` -/
noncomputable def RPark (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = coset W u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, refLen W (a.2 i) = refLen W c}
```

Comparison. `LPark` is the printed definition with no change. The theorems on complex groups use `LPark`. Conventions:

1. Two different definitions have the same short name `RPark`. The one for complex groups (`Library/ComplexReflection/Groups.lean`) uses rank(1 - v_i) in the place of the length. The one for real groups (`Library/Noncrossing/RotationNumbers.lean`) asks that the sum of the lengths is the length of c.
2. They give the same set where the paper uses them. `LPark = RPark` (the form with ranks) is the theorem `LPark_eq`, under condition (D) and for c with a regular eigenvector. The form for real groups agrees because a Coxeter element has the length n.
3. For a general c the three sets can be different. For example for n = 1, k = 1 and c = 1 the set `LPark` is empty, and the set for real groups is not. In print c always has the length n.
4. Most theorems write k as `m + 1`, so k ≥ 1, as in print. The definitions themselves have a meaning also for k = 0.

Test example 1. n = 1, W = {1, -1}, c = -1, k = 1. There are 3 elements: ({1}; 1, c), ({c}; 1, c) and (W; c, 1). The formula gives (kh + 1)^n = 3.

Test example 2. W the symmetric group on 3 letters, k = 1. The cases v_0 = 1, v_0 a reflection, v_0 = c give 6 + 3·3 + 1 = 16 = 4² elements.

### No. 9. The rotation g and the action of W. SAME WITH A CONVENTION

Printed definition: g(C; v_0, ..., v_k) = (Cb⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(k-1)) with b = c v_k c⁻¹. The group acts by u(C; v) = (uC; v).

`Library/Main/Bijection.lean`:

```lean
/-- the rotation as it is printed (spine:eq:g), with `k = m + 1`: `g (C; v_0, ..., v_k) = (C b⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(k-1))`, `b = c v_k c⁻¹` -/
def rotG (c : W) {m : ℕ} (a : Set W × (Fin (m + 2) → W)) : Set W × (Fin (m + 2) → W) :=
  ({g | ∃ t ∈ a.1, g = t * (c * a.2 (Fin.last _) * c⁻¹)⁻¹},
    Fin.cons (c * a.2 (Fin.last _) * c⁻¹ * a.2 0 * (c * a.2 (Fin.last _) * c⁻¹)⁻¹)
      (Fin.cons (c * a.2 (Fin.last _) * c⁻¹) (fun i : Fin m => a.2 i.succ.castSucc)))
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- the generator of the cyclic group: `(C; v_0, ..., v_k) ↦ (C v_0 ... v_(k-1) c⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(k-1))`, `b = c v_k c⁻¹` -/
def Rgen (c : W) {m : ℕ} (a : Set W × (Fin (m + 2) → W)) : Set W × (Fin (m + 2) → W) :=
  ({g | ∃ t ∈ a.1, g = t * ((List.ofFn (Fin.init a.2)).prod * c⁻¹)},
    Fin.cons (c * a.2 (Fin.last _) * c⁻¹ * a.2 0 * (c * a.2 (Fin.last _) * c⁻¹)⁻¹)
      (Fin.cons (c * a.2 (Fin.last _) * c⁻¹) (fun i : Fin m => a.2 i.succ.castSucc)))
```
`Library/ComplexReflection/Groups.lean`:

```lean
/-- the action of `W` on the coset -/
def Ract (w : W) {k : ℕ} (a : Set W × (Fin k → W)) : Set W × (Fin k → W) := ({g | ∃ t ∈ a.1, g = w * t}, a.2)
```

Comparison. `rotG` is the printed map, and the main theorem uses it. `Rgen` multiplies the coset by v_0 ... v_(k-1) c⁻¹. This element is b⁻¹ if the product of the tuple is c (theorem `rotG_eq`). Convention (junk value): on a tuple whose product is not c the two maps are different, and `Rgen` has no meaning there. Each theorem uses the maps on Park_c(k) only.

The number ω. In the main theorem ω is any primitive root of unity of order kh, and c is an element with a regular eigenvector of eigenvalue ω^(-k). This is the printed condition. In the statements for real groups ω = e^(2πi/(kh)) and c is a Coxeter element. This is a special case. The two choices are linked: one cannot keep a Coxeter element c and change ω freely. For example let W be the dihedral group of order 10, k = 1 and ω = e^(4πi/5). The rotation c by 2π/5 has only the eigenvalues e^(2πi/5) and e^(-2πi/5), so ω⁻¹ is not an eigenvalue of c.

Test example. n = 1, W = {1, -1}, k = 1: b = c for the tuples (C; 1, c), so g exchanges ({1}; 1, c) and ({c}; 1, c). For (W; c, 1) we have b = 1, so g fixes it. On the other side T(x) = x³ has the fixed points 0, 1, -1, and ω = -1 exchanges 1 and -1 and fixes 0.

### No. 10. Chains of cosets. SAME

Published definition (Armstrong, Reiner and Rhoades; Rhoades): the chains uW_X1 ⊆ ... ⊆ uW_Xk, where X_i = Fix(p_i) and the p_i are in the interval [1, c] of the absolute order.

`Library/ComplexReflection/Groups.lean`:

```lean
/-- the noncrossing partitions: the interval `[1, c]` of the absolute order -/
def NCpart (c : W) : Set W := {p | rlen p + rlen (p⁻¹ * c) = n}
/-- the absolute order -/
def absLe (p q : W) : Prop := rlen p + rlen (p⁻¹ * q) = rlen q
/-- the chains `u W_(X_1) ⊆ ... ⊆ u W_(X_k)`, `X_i = Fix(π_i)`, `π_i` noncrossing partitions; `W_X` is the pointwise stabilizer of `X` -/
def ChainPark (c : W) (k : ℕ) : Set (Fin k → Set W) :=
  {C | (∃ u : W, ∃ π : Fin k → W, (∀ i, π i ∈ NCpart c) ∧ ∀ i, C i = cosetFix u (π i)) ∧ ∀ i j, i ≤ j → C i ⊆ C j}
```

Comparison. The chain form and the tuple form are different sets. The bijection between them is a theorem (`proposition_chains`, for all groups with (D)), and it is the printed proposition on chains. `NCpart` asks l(p) + l(p⁻¹c) = n; as l(c) = n, this is the interval [1, c].

Limit of the formal statement: it gives the bijection. The formula of g on the chains is not a part of these statements. The printed proposition does not state it also.

Test example. n = 1, W = {1, -1}, k = 1: the chains of length 1 are {1}, {c} and W, thus 3 chains, equal to the 3 elements in test example 1 of No. 8.

## 5. Systems

### No. 11. Parking system. SAME

Printed definition: a W-equivariant map T from V to V whose coordinates are homogeneous polynomials of degree kh + 1 and which has the only zero 0.

`Library/ParkingSpace/ParkingMap.lean`:

```lean
/-- a system of degree `N`: a `W`-equivariant map whose coordinates are homogeneous polynomials of degree `N` and which has the only zero 0 -/
def IsSys (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ (w : W) x, (fun s => eval (mat w *ᵥ x) (T s)) = mat w *ᵥ fun s => eval x (T s)) ∧ (∀ s, (T s).IsHomogeneous N) ∧ ∀ x, (∀ s, eval x (T s) = 0) → x = 0
```
`Library/ParkingSpace/ParkingMap.lean`:

```lean
/-- the set `V^T` of the fixed points -/
def FixT (T : Fin n → MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) := {x | (fun s => eval x (T s)) = x}
```

Comparison. The three clauses are the printed ones. V is ℂⁿ in the coordinates of the matrices. Points to know:

1. In Lean a polynomial is 0 or homogeneous of degree N for the clause `IsHomogeneous N`, so the zero polynomial is accepted as a coordinate. The zero map is not a system, because of the third clause (n ≥ 1).
2. A system can have multiple fixed points. The definition `IsGoodMap` in `Library/ComplexReflection/Groups.lean` is "system and reduced" together. The theorem `good_iff` in `Library/Main/Bijection.lean` says this.

Test example. n = 1, W = {1, -1}, kh + 1 = 3: the systems are the maps a·x³ with a ≠ 0. The map x² is not one (not equivariant), and the map 0 is not one.

### No. 12. Reduced system. SAME

Printed definition: 1 is not an eigenvalue of the differential dT(x) for any fixed point x.

`Library/ParkingSpace/ParkingMap.lean`:

```lean
/-- the matrix of the differential `dT(x)` -/
noncomputable def dT (T : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun s j => eval x (pderiv j (T s))
```
`Library/ParkingSpace/ParkingMap.lean`:

```lean
/-- a reduced map: 1 is not an eigenvalue of `dT(x)` for any fixed point `x` -/
def IsRed (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop := ∀ x ∈ FixT T, ∀ u : Fin n → ℂ, dT T x *ᵥ u = u → u = 0
```
`Library/Strong/Generic.lean`:

```lean
/-- the set `R` of the source: `Θ` is a homogeneous system of parameters and the scheme `V^Θ`, cut out by `(Θ - x)`, is reduced -/
def RR (D : ℕ) : Set (HomW W D) :=
  {Θ | (∀ x, (∀ i, eval x (Θ.1 i) = 0) → x = 0) ∧ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal Θ.1)}
```

Comparison. The second text says "each fixed vector of dT(x) is 0", which is the printed condition. The third text is the form of Rhoades for real groups: the ring of functions on the fixed points has no nilpotent elements. The theorem `reduced_iff` in `Library/Strong/Generic.lean` proves that this is the same as a nonzero determinant det(dT(x) - 1) at each fixed point.

Test example 1 (reduced). n = 1, T(x) = x³: the fixed points are 0, 1, -1, and dT is 0, 3, 3. None is 1.

Test example 2 (a system that is not reduced). W the group of all permutations and even sign changes of x, y, z (this is the symmetric group on 4 letters), k = 1, h = 4, degree 5, T = (x⁵ + xy²z², y⁵ + yz²x², z⁵ + zx²y²). The only zero is 0. At the fixed point (1, 1, 0) the third row of dT is (0, 0, 1), so 1 is an eigenvalue. The map has 1 + 12 + 48 + 16 = 77 fixed points, and a reduced system has 5³ = 125.

### No. 13. Zariski open set. SAME

Standard definition: a subset of a finite-dimensional complex vector space is Zariski open if it is the set of the points where not all functions of some family of polynomial functions are 0.

`Library/Strong/Generic.lean`:

```lean
/-- the polynomial functions on a complex vector space: the algebra of functions that the linear forms generate -/
noncomputable def PolyFun : Subalgebra ℂ (E → ℂ) := Algebra.adjoin ℂ (Set.range fun φ : Module.Dual ℂ E => (φ : E → ℂ))
```
`Library/Strong/Generic.lean`:

```lean
/-- Zariski open: the points at which some function of a set of polynomial functions is not 0 -/
def ZOpen (U : Set E) : Prop := ∃ S : Set (E → ℂ), (∀ f ∈ S, f ∈ PolyFun E) ∧ U = {v | ∃ f ∈ S, f v ≠ 0}
```
`Library/Strong/EverySystem.lean`:

```lean
/-- the reduced systems of degree `D`: the systems such that `1` is not an eigenvalue of the differential at a fixed point -/
def RedSys (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) : Set (EqMaps W D) :=
  {T | IsSystem W D T.1 ∧ ∀ x ∈ VT T.1, ∀ u : Fin n → ℂ, (Matrix.of fun i j => eval x (pderiv j (T.1 i))) *ᵥ u = u → u = 0}
```

Comparison. This is the standard definition without coordinates. An empty family gives the empty set, which is open. So "non-empty" must be a separate clause, and it is one in `intro_all` (real groups) and in `intro_all_duality` (all groups with (D)). The surrounding space is the space of all equivariant homogeneous maps of the degree, the zero map included, as in print.

Test example. n = 1, W = {1, -1}, degree 3: the space is {a·x³ : a in ℂ}, and the reduced systems are the points a ≠ 0. This set is Zariski open and not empty.

### No. 14. A vertex and a unitary degree. SAME WITH A CONVENTION

The proof of Theorem 12.9 (`strong:nr:pair`) uses a line spanned by a nonzero vector v whose stabilizer has that line as its fixed space. The paper calls a degree k unitary when k − 1 is prime to h.

`StrongParking/OpenCase.lean` uses `Vec n` for the space `Fin n → ℂ`.

```lean
def Vertex (W : Subgroup (GL (Fin n) ℂ)) (v : Vec n) : Prop :=
  v ≠ 0 ∧ ∀ y : Vec n, (∀ r : W, IsRefl r → mat r *ᵥ v = v → mat r *ᵥ y = y) →
    ∃ c : ℂ, y = c • v

def UnitaryDegree (d : Fin n → ℕ) (h a : ℕ) : Prop :=
  (∃ i, d i = a) ∧ Nat.Coprime (a - 1) h
```

The common fixed space in `Vertex` contains the line automatically. The last clause gives the converse inclusion. The definition uses the reflections in the stabilizer. They generate the stabilizer by Steinberg's theorem. The Lean proof uses the reflection condition directly. Membership in the degree list is part of `UnitaryDegree`. The restriction to k < h is a separate hypothesis of each local fact.

Test example. For the signed permutation matrices on ℂ² the mirrors through v = (1, 0) intersect in ℂv. The vector (1, 2) lies on no mirror, so it is not a vertex. With degrees 2, 4 and h = 4 both degrees are unitary, and only 2 is below h. For G₃₃, 4 is below h = 18 but fails the test since gcd(3, 18) = 3.

### No. 15. Invariant values and normal separation. SAME WITH A CONVENTION

Steps 1 and 2 in the proof of Theorem 12.9 give an invariant that does not vanish at v and a field on which the linear condition L does not vanish. The two local statements allow any n, any h > 0 and any lists of degrees d and codegrees ds with dᵢ + ds_{σ(i)} = h for some permutation σ.

`StrongParking/OpenCase.lean` uses `Poly n` for the polynomials in n variables over ℂ and `FieldMap n` for n such polynomials.

```lean
def Scalars (v u : Vec n) (F : FieldMap n) (s t : ℂ) : Prop :=
  (∀ i, eval v (F i) = s * v i) ∧ (∀ i, de v u (F i) = t * u i)

def Column (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) (v u : Vec n) (k : ℕ) : Prop :=
  ∃ B ∈ EqMaps W (h + 1 - k), ∃ s t, Scalars v u B s t ∧ s ≠ t
```

- `invariantValues` gives `InvariantValues`. At every vertex and for each lower unitary degree k there exists a homogeneous invariant q of degree k with q(v) ≠ 0.
- `normalSeparation` gives `NormalSeparation`. For every such v and k, every reflection r fixing v and every x moved by r, `Column` holds for u = x − rx. These are exactly the nonzero vectors in the image of 1 − r. The directional derivative `NCL.de` is the sum of the partial derivatives times the coordinates of u. Thus L(B) = t − s, and `s ≠ t` is the required separation.
- The local results assert existence, without prescribing the basic invariant or column of the printed normal form. Neither fact assumes a decomposition of h.

Test example. For the signed permutations above take r(x,y) = (x,−y), u = (0,1) and k = 2. The invariant x² + y² takes the value 1 at v. The equivariant field B(x,y) = (x³,y³) has degree 4 + 1 − 2 = 3. It satisfies B(v) = v and dB(v)u = 0, giving scalars 1 and 0. The field (x² + y²)(x,y) has both scalars 1 and fails the test.

### No. 16. Two unitary degrees. SAME

Theorem 12.9 (`strong:nr:pair`) is `StrongParking.unitary_pair_general`. Its Mathlib-only proposition in `StrongParking.Challenge` is

```lean
def Theorem_12_9 : Prop :=
  ∀ {n h a m : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d : Fin n → ℕ},
    IsComplexReflectionGroup W → IsDegrees W d → IsDuality W h →
    UnitaryDegree d h a → 2 ≤ m → UnitaryDegree d h (m * a) → m * a < h →
    ∃ F, IsSystem W (h + 1) F ∧ ¬ Reduced F
```

- Nos. 2 and 3 give the group, the degree list and (D). The list d can be permuted independently of the witnesses to (D). The proof uses `degrees_perm` to transfer both memberships.
- No. 14 gives exactly the two membership and coprimality tests. The multiplier m in the paper is an integer at least two, so taking it in ℕ does not restrict its range. The degree a is positive, hence a < ma and the bound ma < h puts both degrees below h.
- Nos. 11 and 12 give the system and its failure of reducedness. No vertex, correcting field or decomposition of h is a hypothesis. `StrongParking.Solution.theorem_12_9` converts the group and basis records and uses the same unitary tests by unfolding.

Test example. For G₃₂ take h = 30, a = 12 and m = 2. Both 12 and 24 occur, gcd(11,30) = gcd(23,30) = 1, and 24 < 30. The system has degree 31. For G₃₃ the choice a = 6, m = 3 gives 18, a unitary degree since gcd(17,18) = 1. It fails the strict bound. Taking m = 2 gives 12 and passes.

#### Corollary 12.10 (`strong:nr:four`). The four applications of No. 16

Each proof applies Theorem 12.9 with m = 2. The challenge and solution names keep the earlier number 12.9.

| Group in print | Degree list | h | (a, ma) | Degree of the system | Statement in `StrongParking` | Proposition in `StrongParking.Challenge` |
|---|---|---|---|---|---|---|
| G29 | 4, 8, 12, 20 | 20 | (4, 8) | 21 | `G29` | `Theorem_12_9_G29` |
| G32 | 12, 18, 24, 30 | 30 | (12, 24) | 31 | `G32` | `Theorem_12_9_G32` |
| G33 | 4, 6, 10, 12, 18 | 18 | (6, 12) | 19 | `G33` | `Theorem_12_9_G33` |
| G34 | 6, 12, 18, 24, 30, 42 | 42 | (6, 12) | 43 | `G34` | `Theorem_12_9_G34` |

Each row assumes `IsCRG`, `IsDegrees` for that list and `IsDuality` for that h. The challenge uses `IsComplexReflectionGroup` and writes the two existence conditions with `IsBasicInvariants` and `IsBasicFields`. Condition (D) may be witnessed by different basic invariants. The paper identifies the degree lists by Shephard and Todd, Table VII, and uses well-generation for (D). These Lean statements apply to every W with the given data.

The second form of the corollary (`Remarks/G29Corollary.lean`, `Remarks/GramCorollary.lean`) has no such assumption. Its four groups are `W29`, `grp (M32 ω)`, `grp (M33 ω)` and `grp (M34 ω)`, with ω a primitive third root of unity. Here `grp A` is the subgroup of GL_n(ℂ) that the matrices of the maps x ↦ x − (A_i x) e_i generate, A_i the row i of A. `G29Matrix.main`, `duality32`, `duality33` and `duality34` prove `IsCRG`, `IsDuality` and `IsDegrees` with the numbers of the table. That these are the groups with the numbers 29, 32, 33 and 34 in the list of Shephard and Todd is not a Lean statement; it follows from their list by the rank and the degrees.

The conclusion uses `PARKDEGEN.IsSystem` and the negation of `PaperP.Reduced`. It requires a homogeneous equivariant map with only the zero 0 and a fixed point where the derivative fixes a nonzero vector. In `Solution.lean` the group and basis records are compared field by field. The definitions of a system, reducedness and the two local conclusions agree by unfolding.

### No. 17. The group Π_Z, with δ_∞ and δ_z. SAME WITH A CONVENTION

These definitions are quoted from `Challenge.lean`.

```lean
structure IsUniversalCovering (p : Y → {t : ℂ // t ∉ Z}) : Prop where
  simplyConnected : SimplyConnectedSpace Y
  covering : IsCoveringMap p

def farOut (Z : Finset ℂ) : Set ℂ := {w | ∀ z ∈ Z, ‖z‖ < Real.exp w.re}

def IsEnd (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) : Prop :=
  ContinuousOn j (farOut Z) ∧ ∀ w ∈ farOut Z, (p (j w) : ℂ) = Complex.exp w

def IsLargeCircle (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) (δ : deck p) : Prop :=
  ∀ w ∈ farOut Z, (δ : Y ≃ₜ Y) (j w) = j (w + 2 * Real.pi * Complex.I)

def IsSmallCircle (p : Y → {t : ℂ // t ∉ Z}) (z : ℂ) (δ : deck p) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖) ∧
    ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = z + r * Complex.exp (φ * Complex.I)) ∧ l (2 * Real.pi) = (δ : Y ≃ₜ Y) (l 0)
```

- Section 6.2 of the paper defines Π_Z as the group of the deck transformations of a universal covering of ℂ minus Z. Lean does the same: `deck p` is the group of the homeomorphisms δ of Y with p(δ y) = p(y). The introduction calls Π_Z the fundamental group with the base point far out. `StrongParking.DeckGroup.deck_fundamental` proves that the two groups are the same, with the same elements, and `StrongParking.DeckGroup.reconstruction_fundamental` is Theorem 1.6 with the fundamental group.
- A universal covering is a covering map with a simply connected space Y.
- The pair (R, φ) of the paper is the number w = log R + iφ, so the pairs with R > R_Z are the w with exp(Re w) > |z| for all z in Z. `IsEnd` asks for a continuous map j from these w to Y with p(j(w)) = exp w. This fixes a component of the part of Y far out.
- δ_∞ adds 2πi to w, which is (R, φ) ↦ (R, φ + 2π).
- For δ_z the circle has a radius r such that no other point of Z is in the closed disc. A lift l of the circle goes from l(0) to l(2π) = δ_z l(0). The lift is any one, so δ_z is any element of the conjugacy class, as in the paper.

Test example. For Z = {0} take Y = ℂ, p = exp and j(w) = w. Then δ_∞ and δ_0 are the same map w ↦ w + 2πi.

### No. 18. Roots of a point s, the normalized lift and ρ_s. SAME WITH A CONVENTION

```lean
noncomputable def quotientMap (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun i => eval x (f i)

noncomputable def discriminant (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) :=
  quotientMap f '' {x | ∃ r : W, IsReflection r ∧ mat r *ᵥ x = x}

def IsRootOf (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (s : Fin n → ℂ) (t : ℂ) : Prop :=
  s + t • lastVector last ∈ discriminant W f

structure IsNormalizedLift (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (h : ℕ) (v : Fin n → ℂ) (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y)
    (s : Fin n → ℂ) (x : Y → Fin n → ℂ) : Prop where
  continuous : Continuous x
  lies_over : ∀ y, quotientMap f (x y) = s + (p y : ℂ) • lastVector last
  far_out : Tendsto (fun w : ℂ => Complex.exp (-(w / h)) • x (j w)) (comap Complex.re atTop) (𝓝 v)

def HasMonodromy {W : Subgroup (GL (Fin n) ℂ)} (p : Y → {t : ℂ // t ∉ Z}) (x : Y → Fin n → ℂ) (ρ : deck p →* W) : Prop :=
  ∀ (δ : deck p) (y : Y), x ((δ : Y ≃ₜ Y) y) = mat (ρ δ) *ᵥ x y
```

- The paper calls t a root of s if s + t e_n is in the image of the mirrors. A mirror is the fixed space of a reflection, so this is the set `discriminant`.
- The lift lies over the line: π(x(y)) = s + t(y) e_n. Far out it is t^(1/h)(v + o(1)), uniformly in φ. Lean writes this as exp(-w/h) x(j(w)) → v for Re w → ∞, with no condition on the imaginary part of w, which is the uniformity in φ.
- ρ is the monodromy if x(δ y) = ρ(δ) x(y) for all δ and y.

Test example. Take W = {1, -1} on ℂ, f = x², h = 2, c = -1, v = 1, Z = {0} and s = 0. The only root of s is 0. The lift is x(w) = exp(w/2), and x(w + 2πi) = -x(w). So ρ(δ_∞) = -1 = c^(-1), and the rank of 1 - ρ(δ_0) is 1 = n.

### No. 19. The constructed maps Φ and the action of W x C_(kh). SAME WITH A CONVENTION

```lean
abbrev WC (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) : Type := W × Multiplicative (ZMod N)

noncomputable def actV (ω : ℂ) {N : ℕ} (x : WC W N) : Matrix (Fin n) (Fin n) ℂ := ω ^ (Multiplicative.toAdd x.2).val • mat x.1

def actPark (c : W) {m N : ℕ} (x : WC W N) (a : Set W × (Fin (m + 2) → W)) : Set W × (Fin (m + 2) → W) :=
  leftAct x.1 ((rot c ^ (Multiplicative.toAdd x.2).val) a)

def IsRestriction (T : Fin n → MvPolynomial (Fin n) ℂ) (E : Submodule ℂ (Fin n → ℂ)) {r : ℕ} (e : (Fin r → ℂ) ≃ₗ[ℂ] E)
    (S : Fin r → MvPolynomial (Fin r) ℂ) : Prop :=
  ∀ y : Fin r → ℂ, ((e fun i => eval y (S i) : E) : Fin n → ℂ) = fun i => eval (e y : Fin n → ℂ) (T i)

def IsConstructedFrom (c : W) (m h : ℕ) (ω : ℂ) (T T₁ : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop :=
  (IsSystem W ((m + 1) * h + 1) T₁ ∧ Reduced T₁) ∧
  ∃ (a : ℝ) (b : (Fin n → ℂ) → ℝ → Fin n → ℂ) (F : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)),
    0 < a ∧ (∀ t ∈ Set.Ioc 0 a, IsSystem W ((m + 1) * h + 1) (family T T₁ t) ∧ Reduced (family T T₁ t)) ∧
    (∀ y ∈ Fixed (family T T₁ a), b y a = y ∧ ContinuousOn (b y) (Set.Ioc 0 a) ∧ ∀ t ∈ Set.Ioc 0 a, b y t ∈ Fixed (family T T₁ t)) ∧
    Set.BijOn F (Fixed (family T T₁ a)) (Park c (m + 1)) ∧
    (∀ w : W, ∀ y ∈ Fixed (family T T₁ a), F (mat w *ᵥ y) = leftAct w (F y)) ∧ (∀ y ∈ Fixed (family T T₁ a), F (ω • y) = rot c (F y)) ∧
    ∀ y ∈ Fixed (family T T₁ a), Tendsto (b y) (𝓝[>] 0) (𝓝 (Φ (F y)))
```

- The generator of C_(kh) acts on V by the multiplication by ω, and on the pairs of a coset and a tuple by the rotation g. Lean takes for a class in ℤ/(kh) its representative from 0 to kh - 1. On Park_c(k) and on V this is an action, because g^(kh) = 1 there and ω^(kh) = 1.
- `IsConstructedFrom` lists the steps of the proof of Theorem 8.8: T_1 is a reduced system; T_t = (1-t)T + tT_1 is a reduced system for 0 < t ≤ a; b y is the path on which the fixed point y of T_a moves; F is an isomorphism from V^(T_a) to Park_c(k); and Φ(F(y)) is the limit of the path for t → 0.
- `fixedSpace ω H` is V^H. A point v is in V^H exactly if H is contained in G_v.
- S is the restriction of T to V^H in the coordinates e if e(S(y)) = T(e(y)) for all y.

Test example. For W = {1, -1}, k = 1 and T = T_1 = x³ all T_t are x³, the fixed points are 0, 1 and -1, and the paths are constant. Then Φ is the inverse of the isomorphism F. For v = 0 the group G_v is the whole group, and exactly one parking function lies over v. The multiplicity of 0 is 1.

## 6. Points that this audit did not settle

1. The definitions of published papers were compared through the text of this paper, not from the publications.
2. The equality "order of the Coxeter element = largest degree" is used in No. 4. This audit did not look for a formal proof of it.
3. The definitions behind the list of the groups of rank two (`GST`, `ShephardToddTable`) and behind the Frobenius structure (`IsFrobenius`, `mul`, `star`, `Eu`) are not in this audit. The entries "12.6" and "Section 5.3" of `VERIFY-OTHER.md` print them.
