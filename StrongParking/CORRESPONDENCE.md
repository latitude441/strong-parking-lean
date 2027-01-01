# Correspondence between the paper and the Lean statements

Paper: *The Strong Parking Conjecture for reflection groups*, by W. J. Cahill. The numbers are the printed ones, and the quotations follow the paper for `strong-parking-v1.2`, except for the three entries on Theorem 12.9 and Corollary 12.10 described below. Formulas can have another layout there. In a quotation, `[...]` marks an omission. Other words in square brackets are citations in short form or additions of ours.

For each numbered statement: the printed text, the Lean statement, and every difference between them. The full files are `Statements.lean` and `Separate.lean`
(the numbered statements), the files `Example*.lean` (Examples 2.1, 4.7, 4.10, 5.10, 6.7, 8.2, 10.8, 11.5 and 12.7), the folder `Remarks/` (the remarks and claims in the text without a number), `OpenCase.lean` (Theorem 12.9, two facts used in its proof and Corollary 12.10; the second form of the corollary is in `Remarks/`) and `Challenge.lean` (Theorems 1.1 to 1.7 and 12.9, the two facts and Corollary 12.10, stated from Mathlib definitions only). `CLAIMS.tsv` is the same list as a table.
"Proved" means that the theorem compiles without `sorry` and uses the axioms `propext`, `Classical.choice` and `Quot.sound` only; see `AXIOMS.txt`.

All theorems, propositions, lemmas, corollaries and examples of the paper have a Lean proof, and so have all remarks with a mathematical claim. `CLAIMS.tsv` gives the one entry that uses the published theorem below the status "proved relative to a cited hypothesis".
The last part of this file, "Claims in the text without a number", has the passages for which this folder has a theorem, in the order of the paper; the notes of an entry name the sentences that no theorem states. The status is a statement about the sentences that the entry prints.
This published theorem is a hypothesis; no other statement uses it:

- in Remark 12.8, only for the sentence that there are no other groups: the list of the groups of rank 3 in Shephard and Todd 1954. This sentence is the classification itself, which the paper cites.

So one published result is a hypothesis, of two theorems (`rank_three_of_table` and `remark_12_7_table`). A third one, the tool `remark_12_7`, has the conclusion of `rank_three_of_table` as its hypothesis. No other theorem uses these three. Until `strong-parking-v1.13` the last conclusion of Remark 12.8 had the same hypothesis for `k = 1`. Since `strong-parking-v1.14` it has none: `StrongParking/RankThree/` proves it for all groups of rank three together. Until `strong-parking-v1.12` the existence of the map `ϑ` in Lemma 9.6, Corollary 9.7 and Proposition 9.8 (2) and (3) (Gordon 2003; Gordon and Griffeth 2012, Theorem 2.11) was a second one, with the finite codimension of its ideal. Since `strong-parking-v1.13` Lean proves both ([Section 9.2](#cherednik-system)). The list of Shephard and Todd has one more use, which is not a hypothesis of a Lean theorem: it gives the names of the groups. Lean proves [Corollary 12.10](#four-groups) for the groups of four explicit matrices and for their conjugates, and the statements on the four systems of Section B.7 for the groups with the printed generators. That these are the groups with the names $G_{29}$, $G_{32}$, $G_{33}$, $G_{34}$ and $G_{24}$ to $G_{27}$ is not proved in Lean.

The three entries for [Theorem 12.9](#unitary-pair), its [two local facts](#four-local) and [Corollary 12.10](#four-groups) follow the subsection “Two unitary degrees, and the groups G₂₉, G₃₂, G₃₃ and G₃₄” of the paper for `strong-parking-v1.4`. The entry for Theorem 12.9 was new in that release. The other two are from `strong-parking-v1.3`, where the four group statements had the number 12.9. The second form of Corollary 12.10, for four explicit matrix groups, is new in `strong-parking-v1.8`; Section 7 of [`READERS.md`](READERS.md) has the reading of it. The reader comparisons of 29 December 2026 concerned the two local facts and the four group statements under their earlier numbering. On the same day an AI reader compared Theorem 12.9 with the printed theorem, definitions included: the Lean statement is neither weaker nor stronger than the print, because its hypotheses, ranges and conclusion are the printed ones and its number `h`, which (D) determines there, is the largest degree as in the paper. The earlier reader comparisons below do not cover these entries.
The theorems of `StatementCheck.lean` (names `StrongParking.Statement.…`) are new in `strong-parking-v1.13`; in `strong-parking-v1.14` the third clause of `remark_12_8` lost its hypothesis. They are in the entries on Section 9.2 (the text before Lemma 9.6), Lemma 9.6, Corollary 9.7, Proposition 9.8, Remark 12.8 and Corollary 12.10. The notes "Reader" in these entries are on the other theorems there, not on the new ones. `README.md` says who has read the new ones.

Two readers of two model families compared Theorems 1.1 to 1.7 with the print on the same day, without the names, the comments and the proofs. [`READERS.md`](READERS.md) has their reports. The notes "Two readers" below refer to it. The statements of Theorems 1.6 and 1.7 in `Challenge.lean` are new in `strong-parking-v1.5`. One more reader compared the 15 theorems that are new or have a new form in `strong-parking-v1.5` and `strong-parking-v1.6`, and the definition of a Frobenius structure, with the print, or with a description in words where the paper prints no statement; Section 6 of `READERS.md` has the result. The words "a separate reader ... MATCH" below refer to it.

"Reader" is a separate AI reader. For the remarks, for the claims in the text and for 40 of the numbered statements (the entries with the words "Reader, statement against the print") this reader saw the Lean statement without its comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the print. An entry is "proved" if all its theorems together have every printed clause, also if one of them alone is WEAKER. "Reader verdict: FAITHFUL" in a comment of a Lean file says that the sentence in words next to it says what the Lean statement says. One more reader compared every entry of this file with the printed text that it quotes, and found no entry that claims more than its theorems together have. If the comparison was made with a longer text than the printed one, the entry says so and names the difference.
The entries on the text after Theorem 1.1, on the end of Section 2 and on Section B.7, and the theorems `second_degree`, `order_ten` and `order_ten_exists`, are new in the release `strong-parking-v1.2`. That one more reading of the whole file was made before they came in. The reader of these entries saw the Lean statements, the definitions and the printed sentences, and not the proofs; the verdicts are FAITHFUL and FAITHFUL ON A SMALLER SCOPE. The second verdict is at two entries, "Text after Theorem 1.1" and "Section B.7", and each of them names what is missing. For these two, "proved" means the smaller scope.
After these readings, and before the entries on Theorem 12.9 and Corollary 12.10 came in, a script compared every quotation of this file with the text of the paper. Where a quotation differed, because the paper had changed or because the quotation was not exact, it was corrected: in the text after Theorem 1.4 (Theorem 1.3 is applied to an element with the matching eigenvalue), at the end of Section 2 ("for each map $\Phi$ constructed in the proof of Theorem 8.8"), in the text after Example 2.1 and after Lemma 6.6 (a reference was missing), and in Section B.7, in the entry on Remark 12.8 ("of order $2$", and the reduction modulo $107$). No Lean statement changed. The readers have not read the corrected sentences.

Work of others: the files in `Library/ThirdParty/`, and some other files of `Library/` or parts of them, are changed copies from the
Tau Ceti project and from PaperLib (Apache License 2.0); each file names its source and keeps the notice. Numbers in the names of files and theorems can
differ from the printed numbers; the numbers of `CLAIMS.tsv` and of this file are the printed ones.

The proofs of the theorems in `Statements.lean` and `Separate.lean` are in `Library/` and, for Theorem 12.9 and Corollary 12.10, in `OpenCase.lean`. The files `Example*.lean` hold their own proofs. For 18 statements the folder `ShortProofs/` has a
second proof of the same statement, written along the proof that the paper prints. The last note of each such entry below names it and says where it differs from the print, and
`CLAIMS.tsv` lists it in the column `second_proof`. Proposition B.1 has one more proof, along the printed argument of Appendix B, in the four files `ShortProofs/AppendixB*.lean`. Where the text uses another statement of the paper, a file of `ShortProofs/` can use the proof of that statement in `Library/`.
Reader, for the statements of these second proofs: SAME as the printed ones. Each has the text of the statement in `Statements.lean` or `Separate.lean`, and the notes of its entry hold for it.

Conventions of the Lean files:

- The number `k ≥ 1` of the paper is `m + 1` with `m : ℕ`. A tuple `(v_0, .., v_k)` is a function on `Fin (m + 2)`.
- `V` is `ℂ^n`, as `Fin n → ℂ`. A polynomial map `V → V` is the family of its coordinates.
- A real reflection group is a subgroup of the linear isometries of `ℝ^n`, and `C86.cM W w` is the matrix of `w`. The number `h` is the order of the Coxeter element `c`.
- A complex reflection group is a subgroup of `GL_n(ℂ)`, and `ComplexParking.mat w` is the matrix of `w`. The condition (D) is `IsDuality W h`, or lists `d`, `ds` of the degrees and codegrees with `d_i + ds_i = h`.
- `C86.RPark W c k` and `ComplexParking.LPark c k` are `Park_c(k)` for a real and for a complex group. `VT T` is the set `V^T`.

## Theorem 1.1

Printed text:

> Let $W$ be a finite irreducible real reflection group of rank $n$, let $c$ be a Coxeter element, $k \ge 1$ and $\omega = e^{2\pi i/(kh)}$.
>
> **(1)** There is a reduced system of degree $kh+1$.
>
> **(2)** For every reduced system $T$ of degree $kh+1$ there is a bijection $V^T \to \mathrm{Park}_c(k)$ that commutes with $W$ and carries multiplication by $\omega$ to $g$.
>
> **(3)** For $w \in W$ and $j \in \mathbb Z$, the element $wg^j$ fixes exactly $(kh+1)^m$ elements of $\mathrm{Park}_c(k)$, where $m$ is the multiplicity of the eigenvalue $\omega^j$ of $w$ on $V$. (As $W$ is real, the eigenvalues $\omega^j$ and $\omega^{-j}$ of $w$ have the same multiplicity.)

Status: proved. Lean: `StrongParking.intro_main`; in `Challenge.lean`: `Theorem_1_1`.

In `Challenge.lean`:

```lean
def Theorem_1_1 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W},
    IsRealReflectionGroup W → IsCoxeterElement W c → ∀ m : ℕ,
    realLength W c = n ∧
    (∃ T, IsRealSystem W ((m + 1) * orderOf c + 1) T ∧ Reduced T) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T → HasRealBijection c m T) ∧
    (∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ realPark W c (m + 1) ∧ leftAct w ((rot c ^ j) a) = a} =
      ((m + 1) * orderOf c + 1) ^ (realMat W w).charpoly.rootMultiplicity (omega c m ^ j)) ∧
    ∀ (w : W) (j : ℤ), (realMat W w).charpoly.rootMultiplicity (omega c m ^ j) = (realMat W w).charpoly.rootMultiplicity (omega c m ^ (-j))
```

Differences and notes:

- Two readers: one gave MATCH, the other MISMATCH because of the first clause below, which the print does not have. The formal statement has every printed clause.
- The first clause `realLength W c = n` says that the reflection length of `c` is `n`. The printed theorem does not say it; it is a part of Theorems 1.3 and 3.1.
- The multiplicity of an eigenvalue is its multiplicity as a root of the characteristic polynomial. For a matrix of finite order this is the dimension of the eigenspace.
- The last clause is the sentence in brackets in (3).

## Theorem 1.2

Printed text:

> Let $W$, $c$, $k$ and $\omega$ be as in Theorem 1.1.
>
> **(1)** The reduced systems form a non-empty Zariski open subset of the space of homogeneous equivariant maps of degree $kh+1$.
>
> **(2)** For every system $T$ there is a surjective map $\mathrm{Park}_c(k) \to V^T$ that commutes with $W$ and carries $g$ to multiplication by $\omega$. The number of elements over a point is the multiplicity of the point.
>
> **(3)** The statement "for every system $T$ there is a bijection $V^T \to \mathrm{Park}_c(k)$ that commutes with $W$ and carries multiplication by $\omega$ to $g$" is true if and only if $n = 1$, or $n = 2$ and $k = 1$, or $n = 2$, $k = 2$ and $h$ is odd. The statement "every system is reduced" is true in the same cases and in no other case.
>
> Statements (1) and (2) hold for all $W$, $c$ and $\omega$ of Theorem 1.3.

Status: proved. Lean: `StrongParking.intro_all`, `StrongParking.intro_all_duality`; in `Challenge.lean`: `Theorem_1_2`, `Theorem_1_2_D`.

In `Challenge.lean`:

```lean
def Theorem_1_2 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W},
    IsRealReflectionGroup W → IsCoxeterElement W c → ∀ m : ℕ,
    (ZariskiOpen {T : realMaps W ((m + 1) * orderOf c + 1) | IsRealSystem W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1} ∧
      {T : realMaps W ((m + 1) * orderOf c + 1) | IsRealSystem W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1}.Nonempty) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (realPark W c (m + 1)) (Fixed T) ∧ Set.SurjOn Φ (realPark W c (m + 1)) (Fixed T) ∧
        (∀ w : W, ∀ a ∈ realPark W c (m + 1), Φ (leftAct w a) = realMat W w *ᵥ Φ a) ∧ (∀ a ∈ realPark W c (m + 1), Φ (rot c a) = omega c m • Φ a) ∧
        ∀ v ∈ Fixed T, {a | a ∈ realPark W c (m + 1) ∧ Φ a = v}.ncard = mult T v) ∧
    ((∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → HasRealBijection c m T) ↔
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) ∧
    ((∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T) ↔
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c)))
```

In `Challenge.lean`:

```lean
def Theorem_1_2_D : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ m : ℕ,
    (ZariskiOpen (reducedSystems W ((m + 1) * h + 1)) ∧ (reducedSystems W ((m + 1) * h + 1)).Nonempty) ∧
    ∀ {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) → ∀ {c : W}, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) → ∀ T, IsSystem W ((m + 1) * h + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (Park c (m + 1)) (Fixed T) ∧ Set.SurjOn Φ (Park c (m + 1)) (Fixed T) ∧
        (∀ w : W, ∀ a ∈ Park c (m + 1), Φ (leftAct w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ Park c (m + 1), Φ (rot c a) = ω • Φ a) ∧
        ∀ v ∈ Fixed T, {a | a ∈ Park c (m + 1) ∧ Φ a = v}.ncard = mult T v
```

Differences and notes:

- Two readers, for the two Lean theorems joined by "and": MATCH.
- `ZariskiOpen` is defined on the vector space of the equivariant homogeneous maps: the set is the set of the points where some function of a family of polynomial functions is not 0.
- `mult T v` is the dimension of the local ring at `v` of the equations `T(x) = x`.
- The last sentence of the theorem, on the groups of Theorem 1.3, is the second Lean theorem.
- Reader, for `Theorem_1_2_D` of `Challenge.lean` and its definitions: SAME as the last sentence, that is, (1) and (2) for all `W`, `c` and `ω` of Theorem 1.3.

## Theorem 1.3

Printed text:

> Let $W$ satisfy (D), let $k \ge 1$, let $\omega$ be a primitive root of unity of order $kh$, and let $c \in W$ have the eigenvalue $\omega^{-k}$. For every $\omega$ there are such elements, and they are conjugate. Then $\ell(c) = n$, and (1) and (2) of Theorem 1.1 hold for $W$, $c$ and $\omega$. In (3) the number $m$ is the multiplicity of the eigenvalue $\omega^{-j}$ of $w$. The element $c$ has $n!\,h^n/|W|$ factorizations into $n$ reflections, and the braid group on $n$ strands permutes them transitively.

Status: proved. Lean: `StrongParking.intro_duality`; in `Challenge.lean`: `Theorem_1_3`.

In `Challenge.lean`:

```lean
def Theorem_1_3 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ (m : ℕ) {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) →
    (∃ c : W, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ)))) ∧
    (∀ c c' : W, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) → HasEigenvalue c' (ω ^ (-((m + 1 : ℕ) : ℤ))) → IsConj c c') ∧
    ∀ c : W, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) →
      length c = n ∧
      (∃ T : maps W ((m + 1) * h + 1), T ∈ reducedSystems W ((m + 1) * h + 1)) ∧
      (∀ T ∈ reducedSystems W ((m + 1) * h + 1), HasBijection c m ω T.1) ∧
      (∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ Park c (m + 1) ∧ leftAct w ((rot c ^ j) a) = a} =
        ((m + 1) * h + 1) ^ (mat w).charpoly.rootMultiplicity (ω ^ (-j))) ∧
      (Set.ncard {t : Fin n → W | (∀ i, IsReflection (t i)) ∧ (List.ofFn t).prod = c} : ℚ) = n.factorial * h ^ n / Nat.card W ∧
      ∀ t t' : Fin n → W, (∀ i, IsReflection (t i)) → (List.ofFn t).prod = c → (∀ i, IsReflection (t' i)) → (List.ofFn t').prod = c →
        BraidEq (List.ofFn t) (List.ofFn t')
```

Differences and notes:

- Two readers: MATCH.
- The number of the factorizations is an equation in `ℚ`.
- `BraidEq` is the equivalence relation that the moves `BraidMove` generate. Its classes are the orbits. `BraidMove` is the inverse of the printed move of the braid group; the classes are the same.
- `SatisfiesD` lists the degrees and the codegrees in an order with `d_i + ds_i = h`. The paper orders the lists and puts `h = d_n`. The Lean hypothesis is not stronger.
- Reader, for `Theorem_1_3` of `Challenge.lean` and its definitions: SAME, all sentences: the elements `c` exist and are conjugate, `ℓ(c) = n`, (1), (2), (3) with `ω^{-j}`, the number of the factorizations, and the transitivity.

## Theorem 1.4

Printed text:

> Let $W$ satisfy (D), let $\zeta = e^{2\pi i/h}$, and let $c \in W$ have the eigenvalue $\zeta^{-1}$. Let $k \ge 1$, let $u$ be prime to $kh$, and let $\omega = e^{2\pi iu/(kh)}$. The following statements are equivalent.
>
> **(1)** For every reduced system $T$ there is a bijection $V^T \to \mathrm{Park}_c(k)$ that commutes with $W$ and carries multiplication by $\omega$ to $g$.
>
> **(2)** The elements $c$ and $c^u$ are conjugate in $W$.
>
> **(3)** For some $i$, $u \equiv d^{\ast}_i + 1$ modulo $h$. For real $W$ this means that $u$ is congruent to an exponent of $W$.
>
> **(4)** $\mathbb Q_W \subset \mathbb Q(\zeta)$, and the automorphism $\zeta \mapsto \zeta^u$ of $\mathbb Q(\zeta)$ fixes $\mathbb Q_W$.
>
> The degree of $\mathbb Q_W$ over $\mathbb Q$ is $\varphi(h)$ divided by the number of the $d_i - 1$ that are prime to $h$.

Status: proved. Lean: `StrongParking.intro_roots`; in `Challenge.lean`: `Theorem_1_4`.

In `Challenge.lean`:

```lean
def Theorem_1_4 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h →
    (∀ {c : W}, HasEigenvalue c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ → ∀ (m : ℕ) {u : ℤ}, IsCoprime u (((m + 1) * h : ℕ) : ℤ) →
      List.TFAE [
        ∀ T ∈ reducedSystems W ((m + 1) * h + 1), HasBijection c m (Complex.exp (2 * Real.pi * Complex.I * u / ((m + 1) * h : ℕ))) T.1,
        IsConj c (c ^ u),
        ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)],
        FixesTraceField W h u]) ∧
    (IsRealGroup W → ∀ u : ℤ, (∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)]) ↔ ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (h : ℤ)]) ∧
    (finrank ℚ (traceField W) : ℚ) = h.totient / (Finset.univ.filter fun i => Nat.Coprime (d i - 1) h).card
```

Differences and notes:

- Two readers: one gave MATCH, the other MISMATCH, because Lean states the sentence on real groups in (3) for every integer `u`, and the print has it for `u` prime to `kh`. The formal statement has every printed clause.
- `IsRealGroup W`: `W` is conjugate in `GL_n(ℂ)` to a group of real matrices.
- The four statements are a list in `List.TFAE`. The two sentences on exponents and on the degree of `ℚ_W` are the second and the third clause. The degree is an equation in `ℚ`.

Printed text after the theorem:

> For the dihedral group of order $10$, $k = 1$ and $u = 2$, every system is reduced, and no system has the bijection in (1). Indeed, $\zeta^{-1}$ is a simple eigenvalue of $c$, so by Theorem 1.3 the element $cg$ fixes $h+1 = 6$ parking functions. But $c$ together with multiplication by $\zeta^2$ fixes only the point $0$, because $\zeta^{-2}$ is not an eigenvalue of $c$.
>
> [...]
>
> Statement (1) concerns only the reduced systems. By Theorem 1.3, applied to an element of $W$ with the eigenvalue $\omega^{-k}$ in place of $c$, their fixed point sets are all isomorphic, with the actions of $W$ and of multiplication by $\omega$, so the bijection exists for all of them or for none. For real $W$ it exists for *all* systems if and only if $(W,k)$ is one of the cases of Theorem 1.2(3) and $u$ is congruent to an exponent of $W$ modulo $h$. Indeed, suppose that every system has the bijection. Then every system has $(kh+1)^n$ fixed points and is reduced. So Theorem 1.2(3) gives the first condition, on the group and the parameter, and Theorem 1.4 gives the second, on the root of unity. The converse follows from the same two theorems.

Status of this text: proved. Lean: `StrongParking.Remarks.bijection_for_all_systems`, `StrongParking.Remarks.some_or_all`, `StrongParking.Remarks.dihedral_ten`, `StrongParking.Remarks.dihedral_ten_matrices` (file `Remarks/AllSystemsRoots.lean`), `StrongParking.TextOrderTen.order_ten`, `StrongParking.TextOrderTen.order_ten_exists` (file `Remarks/TextOrderTen.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
theorem bijection_for_all_systems {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {d : Fin n → ℕ} (hd : IsDegrees (cx W) d) (m : ℕ) {u : ℤ}
    (hu : IsCoprime u (((m + 1) * orderOf c : ℕ) : ℤ)) :
    (∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → IsoU c m u T) ↔
      (n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) ∧ ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (orderOf c : ℤ)]
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
theorem some_or_all {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) {u : ℤ} (hu : IsCoprime u (((m + 1) * orderOf c : ℕ) : ℤ)) :
    (∃ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T ∧ IsoU c m u T) ↔ ∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → PaperP.Reduced T → IsoU c m u T
```

Formal text:

```lean
theorem dihedral_ten :
    (∃ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W), NCCount.IsFinIrrRefl W ∧ NCCount.IsCoxeterElt W c ∧ Nat.card W = 10) ∧
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c → Nat.card W = 10 →
      orderOf c = 5 ∧ (∃ T, PaperP.IsSys W 6 T) ∧ (∀ T, PaperP.IsSys W 6 T → PaperP.Reduced T) ∧ ∀ T, PaperP.IsSys W 6 T → ¬ IsoU c 0 2 T
```

Formal text:

```lean
theorem dihedral_ten_matrices :
    (IsCRG (Printed.Dih 5) ∧ Nat.card (Printed.Dih 5) = 10 ∧ PaperP.DualData (Printed.Dih 5) ![2, 5] ![3, 0] 5) ∧
    (∃ T : PARKDEGEN.EqMaps (Printed.Dih 5) 6, PARKDEGEN.IsSystem (Printed.Dih 5) 6 T.1) ∧
    (∀ T : PARKDEGEN.EqMaps (Printed.Dih 5) 6, PARKDEGEN.IsSystem (Printed.Dih 5) 6 T.1 → T ∈ PARKDEGEN.RedSys (Printed.Dih 5) 6) ∧
    (∃ c : Printed.Dih 5, Galois.IsEig c (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)))⁻¹) ∧
    ∀ c : Printed.Dih 5, Galois.IsEig c (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)))⁻¹ →
      ∀ T : PARKDEGEN.EqMaps (Printed.Dih 5) 6, PARKDEGEN.IsSystem (Printed.Dih 5) 6 T.1 →
        ¬ PaperP.Iso c 0 (Complex.exp (2 * Real.pi * Complex.I * (2 : ℤ) / ((0 + 1) * 5 : ℕ))) T.1
```

Formal text:

```lean
variable {W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))}
theorem order_ten {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h10 : Nat.card W = 10) {ζ : ℂ} (hζ : ζ = Complex.exp (2 * Real.pi * Complex.I / 5)) :
    orderOf c = 5 ∧ PaperP.omR c 0 = ζ ∧ Remarks.omU c 0 2 = ζ ^ 2 ∧
    (C86.cM W c).charpoly.rootMultiplicity ζ⁻¹ = 1 ∧
    Set.ncard {a | a ∈ C86.RPark W c 1 ∧ PaperP.lact c (PaperP.rot c a) = a} = 6 ∧
    (∀ x : Fin 2 → ℂ, C86.cM W c *ᵥ x = (ζ ^ 2)⁻¹ • x → x = 0) ∧
    (∀ x : Fin 2 → ℂ, ζ ^ 2 • (C86.cM W c *ᵥ x) = x ↔ x = 0) ∧
    ∀ T, PaperP.IsSys W 6 T → {x | x ∈ VT T ∧ ζ ^ 2 • (C86.cM W c *ᵥ x) = x} = {0}
```

Formal text:

```lean
theorem order_ten_exists : ∃ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W),
    NCCount.IsFinIrrRefl W ∧ NCCount.IsCoxeterElt W c ∧ Nat.card W = 10
```

Differences and notes:

- Reader: `bijection_for_all_systems` SAME; `some_or_all` STRONGER (one system with the bijection, reduced or not, gives it for every reduced system); `dihedral_ten` and `dihedral_ten_matrices` SAME.
- `IsoU c m u T` is the bijection for the system `T` and `ω = e^(2πiu/(kh))`, `k = m + 1`. The number `u` is prime to `kh`, as in Theorem 1.4.
- "The dihedral group of order 10" is every finite irreducible real reflection group of rank 2 with 10 elements; one exists. `dihedral_ten_matrices` is the same for the matrix group of Section 13.
- That all reduced systems have isomorphic fixed point sets is Theorem 1.3, for an element of `W` with the eigenvalue `ω^(-k)` in place of `c`; it is not a part of `some_or_all`.
- The two reasons of the print are `order_ten`. Reader: FAITHFUL; it holds for each such group and each Coxeter element. `order_ten_exists`: FAITHFUL; such a group exists.
- In `order_ten`, "simple eigenvalue" is: a root of the characteristic polynomial of multiplicity 1. The number 6 comes from Theorem 1.1(3); the print cites Theorem 1.3, and the two agree for real groups. `PaperP.omR c 0` is `ω` for `u = 1`, and `Remarks.omU c 0 2` is `ω` for `u = 2`.

## Theorem 1.5

Printed text:

> Let $W$ satisfy (D), let $k \ge 1$, and let $c$ be as in Theorem 1.4. Let $\mathrm{NC}^{(k)}$ be the set of tuples $(v_0, \ldots, v_k)$ with $v_0 \cdots v_k = c$ and $\sum_i \ell(v_i) = n$, and put
>
> $$\mathrm{Cat}^{(k)}(q) = \prod_{i=1}^n \frac{1 - q^{kh+d_i}}{1 - q^{d_i}} .$$
>
> **(1)** $|\mathrm{NC}^{(k)}| = \mathrm{Cat}^{(k)}(1)$.
>
> **(2)** Put $b = cv_kc^{-1}$ and $\omega = e^{2\pi i/(kh)}$. The $j$-th power of the map
>
> $$(v_0, \ldots, v_k) \mapsto (bv_0b^{-1}, b, v_1, \ldots, v_{k-1})$$
>
> fixes $\mathrm{Cat}^{(k)}(\omega^j)$ elements of $\mathrm{NC}^{(k)}$.
>
> **(3)** Put $\eta = e^{2\pi i/((k+1)h)}$. The $j$-th power of the map
>
> $$(v_0, \ldots, v_k) \mapsto (b, v_0, \ldots, v_{k-1})$$
>
> fixes $\mathrm{Cat}^{(k)}(\eta^j)$ elements of $\mathrm{NC}^{(k)}$.

Status: proved. Lean: `StrongParking.intro_sieving`; in `Challenge.lean`: `Theorem_1_5`.

In `Challenge.lean`:

```lean
def Theorem_1_5 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ {c : W},
    HasEigenvalue c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ → ∀ m : ℕ,
    ∃ P : Polynomial ℕ, (∀ P' : Polynomial ℕ, IsCat d h (m + 1) P' ↔ P' = P) ∧
      ((NC c (m + 1)).ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) 1 ∧
      (∀ j : ℤ, ({v | v ∈ NC c (m + 1) ∧ (rotTuple c ^ j) v = v}.ncard : ℂ) =
        P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)) ^ j)) ∧
      ∀ j : ℤ, ({v | v ∈ NC c (m + 1) ∧ (shiftTuple c ^ j) v = v}.ncard : ℂ) =
        P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 + 1) * h : ℕ)) ^ j)
```

Differences and notes:

- Two readers: one gave MATCH, the other MISMATCH, because Lean adds that the coefficients are natural numbers. The formal statement has every printed clause.
- `Cat^(k)(q)` is the one polynomial `P` with natural coefficients and `P ∏ (1 - q^(d_i)) = ∏ (1 - q^(k h + d_i))`. Lean proves that it exists and is unique.
- `rotTuple c` is the map of (2), `shiftTuple c` the map of (3).
- Reader, for `Theorem_1_5` of `Challenge.lean` and its definitions: STRONGER. It has (1), (2) and (3) for every integer `j`; it adds that the coefficients of `Cat^(k)(q)` are natural numbers.

## Theorem 1.6

Printed text:

> Let $W$ satisfy (D), let $c$ and $v$ be as above, and let $Z \subset \mathbb C$ be finite and not empty. The map $s \mapsto \rho_s$ is a bijection from the set of points $s \in \mathbb C^n$ with all roots in $Z$ onto the set of homomorphisms $\rho \colon \Pi_Z \to W$ with
>
> $$\rho(\delta_\infty) = c^{-1}, \qquad \sum_{z \in Z} \operatorname{rk}(1-\rho(\delta_z)) = n .$$

Status: proved. Lean: `StrongParking.proposition_triv`, `StrongParking.DeckGroup.reconstruction_fundamental` (file `Remarks/DeckGroup.lean`, with the fundamental group); in `Challenge.lean`: `Theorem_1_6`, and `Theorem_1_6_objects` for the existence of the objects.

In `Challenge.lean`:

```lean
def Theorem_1_6 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d ds : Fin n → ℕ} {h : ℕ} {last : Fin n} {c : W} {v : Fin n → ℂ},
    SatisfiesD W d ds h → IsBasicInvariants W f d → Monotone d → (∀ i, i ≤ last) → h = d last →
    mat c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / h)) • v → quotientMap f v = lastVector last →
    ∀ {Z : Finset ℂ}, Z.Nonempty →
    ∀ {Y : Type} [TopologicalSpace Y] {p : Y → {t : ℂ // t ∉ Z}} {j : ℂ → Y} {δinf : deck p} {δ : ℂ → deck p},
      IsUniversalCovering p → IsEnd p j → IsLargeCircle p j δinf → (∀ z ∈ Z, IsSmallCircle p z (δ z)) →
      ∃ P : (Fin n → ℂ) → (deck p →* W),
        (∀ s ∈ pointsWithRootsIn W f last Z, ∃! x : Y → Fin n → ℂ, IsNormalizedLift f last h v p j s x) ∧
        (∀ s ∈ pointsWithRootsIn W f last Z, ∀ x, IsNormalizedLift f last h v p j s x → ∀ ρ : deck p →* W, HasMonodromy p x ρ ↔ ρ = P s) ∧
        Set.BijOn P (pointsWithRootsIn W f last Z) {ρ | ρ δinf = c⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (δ z))).rank = n}
```

In `Challenge.lean`:

```lean
def Theorem_1_6_objects : Prop :=
  (∀ Z : Finset ℂ, Z.Nonempty →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) (δinf : deck p) (δ : ℂ → deck p),
      IsUniversalCovering p ∧ IsEnd p j ∧ IsLargeCircle p j δinf ∧ ∀ z ∈ Z, IsSmallCircle p z (δ z)) ∧
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ} {last : Fin n},
    SatisfiesD W d ds h → Monotone d → (∀ i, i ≤ last) →
    h = d last ∧ ∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (c : W) (v : Fin n → ℂ), IsBasicInvariants W f d ∧
      mat c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / h)) • v ∧ quotientMap f v = lastVector last
```

Differences and notes:

- **The group `Π_Z`.** The introduction takes the fundamental group of `ℂ \ Z` with the base point far out. Lean takes the group `deck p` of the deck transformations of a universal covering, with a fixed component far out, as Section 6.2 of the paper does. `StrongParking.DeckGroup.deck_fundamental` proves that the two groups are the same, with the same elements, and `StrongParking.DeckGroup.reconstruction_fundamental` is Theorem 1.6 with the fundamental group.
- A separate reader compared `reconstruction_fundamental` and `deck_fundamental` with the print: MATCH ([`READERS.md`](READERS.md), Section 6). The base point is any point `b` with `|b| > |z|` for all `z` in `Z`; the paper takes it on the positive real axis.
- `P s` is `ρ_s`. The first clause says that there is exactly one normalized lift, the second one that `P s` is its monodromy and the only one. The third clause is the bijection.
- `δ z` is any element that belongs to a small positive circle around `z`, so the statement holds for each choice in the conjugacy class.
- `Theorem_1_6_objects` says that the covering, the component, `δ_∞`, the `δ_z`, the invariants `f`, `c` and `v` exist. A separate reader compared it with a description in words: MATCH ([`READERS.md`](READERS.md), Section 6).
- Two readers, for `Theorem_1_6` of `Challenge.lean` and its definitions: MATCH.
- `proposition_triv` has one more hypothesis than the print (`IsPencil`, two matrices of polynomials). Such matrices always exist, and `Theorem_1_6` does not have this hypothesis.
- Reader, for `proposition_triv`, statement against the print: SAME. The Lean statement (that of Proposition 7.3) also has the existence and the uniqueness of each `ρ_s`, and it does not ask that `Z` is not empty; for `Z` empty both sets are empty.
- The paper proves this theorem as Proposition 7.3. The formal text and the notes are in the entry on that proposition.

## Theorem 1.7

Printed text:

> Let $T$ be a system of degree $kh+1$, and let $\Phi$ be a map constructed in the proof of Theorem 8.8. Let $v \in V^T$, and let $G_v$ be the stabilizer of $v$ in $W \times C_{kh}$. Then for every subgroup $H$ of $G_v$ exactly $\operatorname{mult}_{V^H}(v)$ elements of $\Phi^{-1}(v)$ are fixed by $H$. So, up to isomorphism, the $G_v$-set $\Phi^{-1}(v)$ does not depend on $T_1$, on $a$ or on the isomorphism $V^{T_a} \to \mathrm{Park}_c(k)$.

Status: proved. Lean: `StrongParking.collision_printed`, with `StrongParking.ConstructedMaps.constructed_deform` and `StrongParking.ConstructedMaps.constructed_marks` (file `Remarks/ConstructedMaps.lean`); in `Challenge.lean`: `Theorem_1_7`, and `Theorem_1_7_objects` for the existence of the objects.

In `Challenge.lean`:

```lean
def Theorem_1_7 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ (m : ℕ) {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) →
    ∀ {c : W}, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) → ∀ T, IsSystem W ((m + 1) * h + 1) T →
    ∀ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, IsConstructed c m h ω T Φ → ∀ v ∈ Fixed T,
      (∀ (H : Subgroup (WC W ((m + 1) * h))) (hv : v ∈ fixedSpace ω H) (r : ℕ) (e : (Fin r → ℂ) ≃ₗ[ℂ] fixedSpace ω H),
        (∃ S, IsRestriction T (fixedSpace ω H) e S) ∧
        ∀ S, IsRestriction T (fixedSpace ω H) e S → {a | a ∈ fibre c Φ v ∧ ∀ x ∈ H, actPark c x a = a}.ncard = mult S (e.symm ⟨v, hv⟩)) ∧
      ∀ Φ' : Set W × (Fin (m + 2) → W) → Fin n → ℂ, IsConstructed c m h ω T Φ' →
        ∃ β : Set W × (Fin (m + 2) → W) → Set W × (Fin (m + 2) → W), Set.BijOn β (fibre c Φ v) (fibre c Φ' v) ∧
          ∀ x : WC W ((m + 1) * h), actV ω x *ᵥ v = v → ∀ a ∈ fibre c Φ v, actPark c x a ∈ fibre c Φ v ∧ β (actPark c x a) = actPark c x (β a)
```

In `Challenge.lean`:

```lean
def Theorem_1_7_objects : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ (m : ℕ) {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) →
    ∀ {c : W}, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) →
      (∀ a ∈ Park c (m + 1), rot c a ∈ Park c (m + 1) ∧ (rot c ^ ((m + 1) * h)) a = a ∧
        ∀ w : W, leftAct w a ∈ Park c (m + 1) ∧ rot c (leftAct w a) = leftAct w (rot c a)) ∧
      (∃ T₁, IsSystem W ((m + 1) * h + 1) T₁ ∧ Reduced T₁) ∧
      ∀ T, IsSystem W ((m + 1) * h + 1) T →
        (∀ T₁, IsSystem W ((m + 1) * h + 1) T₁ → Reduced T₁ → ∃ Φ, IsConstructedFrom c m h ω T T₁ Φ) ∧
        ∀ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, IsConstructed c m h ω T Φ →
          Set.MapsTo Φ (Park c (m + 1)) (Fixed T) ∧ Set.SurjOn Φ (Park c (m + 1)) (Fixed T)
```

Differences and notes:

- `Theorem_1_7` is the whole printed theorem in one statement. It follows from `collision_printed`, which is about a wider class of maps, and from the theorem that the constructed maps belong to this class.
- `IsConstructed c m h ω T Φ` has the data of the proof of Theorem 8.8: the reduced system `T_1`, the number `a`, the paths of the fixed points and the isomorphism.
- "`H` is a subgroup of `G_v`" is written as "`v` is in `V^H`" (`v ∈ fixedSpace ω H`), which is the same.
- `mult_(V^H)(v)` is the multiplicity of the restriction of `T` to `V^H`, in any linear coordinates `e` of `V^H`. Lean also states that this restriction exists.
- `Theorem_1_7_objects` says that `W × C_(kh)` acts on `Park_c(k)`, that there is a reduced system, and that each `T` and each reduced `T_1` give a constructed map, which is surjective. A separate reader compared it with a description in words: MATCH ([`READERS.md`](READERS.md), Section 6).
- Two readers, for `Theorem_1_7` of `Challenge.lean` and its definitions: MATCH.
- The paper proves this theorem as Corollary 8.9, and it prints the same words there. The Lean theorems of `Statements.lean` and `Remarks/ConstructedMaps.lean` are the same. The formal text and the notes are in the entry on that corollary.
- The text before the theorem, on the maps `Φ`, is in the entry on the proof of Theorem 8.8.

## Example 2.1

Printed text:

> Let $W$ be the group of permutations and even sign changes of the coordinates of $\mathbb C^3$. It is isomorphic to $S_4$, and $h = 4$. Let $k = 1$, so $\omega = \sqrt{-1}$ and the degree is $5$. Put
>
> $$T(x,y,z) = \bigl(x^5 + 2xy^2z^2,\ y^5 + 2yx^2z^2,\ z^5 + 2zx^2y^2\bigr) .$$
>
> This map commutes with the permutations and with all sign changes.
>
> *It is a system.* Let $T(x,y,z) = 0$ and $X = x^2$, $Y = y^2$, $Z = z^2$. If $xyz \ne 0$, then $X^2 = -2YZ$, $Y^2 = -2XZ$ and $Z^2 = -2XY$. The product of the three equations is $(XYZ)^2 = -8(XYZ)^2$, a contradiction. If $x = 0$, then $y^5 = z^5 = 0$. By symmetry $0$ is the only zero.
>
> *The fixed points.* Let $xyz \ne 0$. Then $X^2 + 2YZ = Y^2 + 2XZ = Z^2 + 2XY = 1$. The differences of these equations are $(X-Y)(X+Y-2Z) = 0$ and $(Y-Z)(Y+Z-2X) = 0$. If $X = Y$, then the first and the third equation give $(X-Z)^2 = 0$. If $Y = Z$, then in the same way $X = Y$. If $X + Y = 2Z$ and $Y + Z = 2X$, then $X - Z = 2(Z-X)$. So $X = Y = Z$ in all cases, and $3X^2 = 1$. This gives $16$ points. If exactly one coordinate is $0$, the other two are fourth roots of unity; this gives $48$ points. If exactly two coordinates are $0$, there are $12$ points. With the origin we have $16 + 48 + 12 + 1 = 77$ fixed points, and not $5^3 = 125$.
>
> *The multiplicities.* At $0$ the differential is $0$. At $(0,0,z)$ with $z^4 = 1$ it has the eigenvalues $0, 0, 5$. At $(0,y,z)$ with $y^4 = z^4 = 1$ it is the diagonal matrix with the entries $2y^2z^2 = \pm 2$, $5$, $5$, so these $61$ points are simple. At $v = (s,s,s)$ with $3s^4 = 1$ the diagonal entries of $dT(v)$ are $7s^4 = 7/3$ and the other entries are $4s^4 = 4/3$. Hence $dT(v)$ has the eigenvalue $5$ on $\mathbb C v$ and the eigenvalue $7/3 - 4/3 = 1$ on the plane orthogonal to $v$, and $v$ is not simple. The group $W$ and multiplication by $\omega$ permute the $16$ points $(\pm s, \pm s, \pm s)$, $3s^4 = 1$, transitively, so they have the same multiplicity, and it is $(125 - 61)/16 = 4$. In Theorem 8.8 each of them is the image of four parking functions.
>
> *The four parking functions over $v$.* Let $v = (s,s,s)$. An element of $W \times C_4$ acts by $x \mapsto \omega^j(\epsilon_i x_{\sigma(i)})_i$ with a permutation $\sigma$ and signs $\epsilon_i$ of product $1$. If it fixes $v$, then $\omega^j \epsilon_i = 1$ for all $i$, so $\omega^j = \pm1$ and $\omega^{3j} = 1$. Hence $\omega^j = 1$ and all $\epsilon_i$ are $1$, and the stabilizer of $v$ is the group $S_3$ of coordinate permutations. A transposition fixes a plane, for example $x = y$. With $X = x^2$ and $Z = z^2$ the equations in this plane are $X^2 + 2XZ = 1$ and $Z^2 + 2X^2 = 1$ near $v$. Near $v$ the functions $X$ and $Z$ are coordinates of the plane. The difference of the equations is $(X-Z)^2 = 0$. The differential of $X^2 + 2XZ$ at $v$ is $2X(2\,dX + dZ)$, so the curve $X^2 + 2XZ = 1$ is smooth at $v$ and transverse to the line $X = Z$. So $v$ has multiplicity $2$ in this plane, while on the line $x = y = z$ it is simple. Take a surjection as in the proof of Theorem 8.8. By Corollary 8.9 the number of parking functions over this point that a subgroup fixes is the multiplicity of the point in the space of all vectors that the subgroup fixes. For the subgroups of order $1$, $2$, $3$ and $6$ this space is the whole space, a plane, and in the last two cases the line above. So they fix $4$, $2$, $1$ and $1$ of the four parking functions. Therefore $S_3$ fixes one of them and permutes the other three transitively.

Status: proved. Lean: `StrongParking.Tex_sys`, `StrongParking.mult_four`, `StrongParking.example_four`, `StrongParking.stab_S3`, `StrongParking.example_marks`, `StrongParking.example_triple`.

Formal text:

```lean
variable {n : ℕ}
theorem Tex_sys : IsSystem (P6R95.cx W4) 5 Tex
```

Formal text:

```lean
theorem mult_four {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) : mult Tex ![s0, s0, s0] = 4
```

Formal text:

```lean
theorem example_four {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) {T' : Fin 3 → MvPolynomial (Fin 3) ℂ} {Φ} (hT' : IsGoodMap (P6R95.cx W4) 5 T')
    (hΦ : IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) : {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0]}.ncard = 4
```

Formal text:

```lean
theorem stab_S3 {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) (w : W4) (j : ℕ) :
    pmat (om 1 4) (HXP6R95Aux.e W4 w, j) *ᵥ ![s0, s0, s0] = ![s0, s0, s0] ↔ 4 ∣ j ∧ w ∈ S3
```

Formal text:

```lean
variable {n : ℕ}
theorem example_marks {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    (∃ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' ∧ IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) ∧
    ∀ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' → IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ →
      {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 (s 1)) a = a}.ncard = 2 ∧
      {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 (s 1 * s 2)) a = a}.ncard = 1 ∧
      {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 (s 1)) a = a ∧ Ract (HXP6R95Aux.e W4 (s 2)) a = a}.ncard = 1
```

Formal text:

```lean
theorem example_triple {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) {T' : Fin 3 → MvPolynomial (Fin 3) ℂ} {Φ} (hT' : IsGoodMap (P6R95.cx W4) 5 T')
    (hΦ : IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) :
    (∀ u ∈ S3, ∀ a, a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] → Ract (HXP6R95Aux.e W4 u) a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ (Ract (HXP6R95Aux.e W4 u) a) = ![s0, s0, s0]) ∧
    ∃ a0, (a0 ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a0 = ![s0, s0, s0]) ∧ (∀ u ∈ S3, Ract (HXP6R95Aux.e W4 u) a0 = a0) ∧
      {a | (a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0]) ∧ a ≠ a0}.ncard = 3 ∧
      ∀ a b, (a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0]) ∧ a ≠ a0 → (b ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ b = ![s0, s0, s0]) ∧ b ≠ a0 →
        ∃ u ∈ S3, Ract (HXP6R95Aux.e W4 u) a = b
```

Differences and notes:

- `W4` is the group of the example, `s 0, s 1, s 2` are its simple reflections, `Tex` is the map `T`.
- `Tex_sys`: `T` is a system of degree 5. `mult_four`: each point `(s,s,s)` with `3 s^4 = 1` has the multiplicity 4, so `T` is not reduced. `stab_S3`: the stabilizer of this point. `example_four`, `example_marks` and `example_triple`: the fibre over it has 4 elements; the subgroups of order 2, 3 and 6 fix 2, 1 and 1 of them; the fibre is one fixed point and one orbit of three elements.

Printed text after the example:

> In Example 2.1 the coefficient $2$ of the mixed terms is chosen for the points $(s,s,s)$: it is the only coefficient for which the differential at such fixed points has the eigenvalue $1$ on the plane orthogonal to $(1,1,1)$.

Status of the other sentences and of the sentence after the example: proved. Lean: `StrongParking.ExampleS4.example_rank_three`, `StrongParking.ExampleS4.example_coefficient` (file `ExampleS4.lean`), `StrongParking.ExampleS4.example_points` (file `ExampleS4Points.lean`), `StrongParking.ExampleS4.example_subgroups` (file `ExampleS4Subgroups.lean`).

Formal text:

```lean
theorem example_rank_three :
    -- the group
    (∀ w : W4, ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∏ i, ε i = 1 ∧ ∀ x i, (C86.cM W4 w *ᵥ x) i = ε i * x (σ i)) ∧
    (∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ), (∀ i, ε i = 1 ∨ ε i = -1) → ∏ i, ε i = 1 → ∃! w : W4, ∀ x i, (C86.cM W4 w *ᵥ x) i = ε i * x (σ i)) ∧
    Nonempty (W4 ≃* Equiv.Perm (Fin 4)) ∧ (∃ c : W4, NCCount.IsCoxeterElt W4 c) ∧ (∀ c : W4, NCCount.IsCoxeterElt W4 c → orderOf c = 4) ∧
    Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I ∧
    -- the map
    (∀ x y z : ℂ, (fun i => eval ![x, y, z] (Tex i)) = ![x ^ 5 + 2 * x * y ^ 2 * z ^ 2, y ^ 5 + 2 * y * x ^ 2 * z ^ 2, z ^ 5 + 2 * z * x ^ 2 * y ^ 2]) ∧
    (∀ i, (Tex i).IsHomogeneous 5) ∧
    (∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ), (∀ i, ε i = 1 ∨ ε i = -1) → ∀ x i, eval (fun i => ε i * x (σ i)) (Tex i) = ε i * eval x (Tex (σ i))) ∧
    (∀ x, (∀ i, eval x (Tex i) = 0) → x = 0) ∧
    -- the fixed points
    (∀ x : Fin 3 → ℂ, (∀ i, x i ≠ 0) → (x ∈ VT Tex ↔ 3 * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2)) ∧
    (∀ x : Fin 3 → ℂ, (∃ i, x i = 0) → (x ∈ VT Tex ↔ ∀ i, x i = 0 ∨ x i ^ 4 = 1)) ∧
    {x | x ∈ VT Tex ∧ ∀ i, x i ≠ 0}.ncard = 16 ∧ {x | x ∈ VT Tex ∧ ∃! i, x i = 0}.ncard = 48 ∧ {x | x ∈ VT Tex ∧ ∃! i, ¬ x i = 0}.ncard = 12 ∧ (0 : Fin 3 → ℂ) ∈ VT Tex ∧
    (VT Tex).ncard = 77 ∧ 16 + 48 + 12 + 1 = 77 ∧ 77 ≠ 5 ^ 3 ∧ (∀ c : W4, NCCount.IsCoxeterElt W4 c → (LPark (HXP6R95Aux.e W4 c) 1).ncard = 5 ^ 3) ∧ 61 + 16 * 4 = 5 ^ 3 ∧
    -- the differentials
    J Tex 0 = 0 ∧ (∀ z : ℂ, z ^ 4 = 1 → J Tex ![0, 0, z] = diagonal ![0, 0, 5]) ∧
    (∀ y z : ℂ, y ^ 4 = 1 → z ^ 4 = 1 → J Tex ![0, y, z] = diagonal ![2 * y ^ 2 * z ^ 2, 5, 5] ∧ (2 * y ^ 2 * z ^ 2 = 2 ∨ 2 * y ^ 2 * z ^ 2 = -2)) ∧
    {x | x ∈ VT Tex ∧ ∃ i, x i = 0}.ncard = 61 ∧ (∀ x ∈ VT Tex, (∃ i, x i = 0) → (∀ v, J Tex x *ᵥ v = v → v = 0) ∧ mult Tex x = 1) ∧
    (∀ s : ℂ, 3 * s ^ 4 = 1 → (∀ i j, J Tex ![s, s, s] i j = if i = j then 7 / 3 else 4 / 3) ∧ J Tex ![s, s, s] *ᵥ ![s, s, s] = (5 : ℂ) • ![s, s, s] ∧
      ∀ v : Fin 3 → ℂ, v ⬝ᵥ ![s, s, s] = 0 → J Tex ![s, s, s] *ᵥ v = v) ∧
    -- the 16 points
    (∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → ∀ (w : W4) (j : ℕ), Complex.I ^ j • (C86.cM W4 w *ᵥ x) ∈ VT Tex ∧ ∀ i, (Complex.I ^ j • (C86.cM W4 w *ᵥ x)) i ≠ 0) ∧
    (∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → ∀ y ∈ VT Tex, (∀ i, y i ≠ 0) → ∃ (w : W4) (j : ℕ), y = Complex.I ^ j • (C86.cM W4 w *ᵥ x)) ∧
    (∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → mult Tex x = 4) ∧ (125 - 61) / 16 = 4 ∧
    -- rank one and two
    (∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c → n = 1 ∨ n = 2 →
      ∀ T, PaperP.IsSys W (orderOf c + 1) T → PaperP.Reduced T) ∧
    -- the plane `x = y` and the line `x = y = z`
    (∀ a b : ℂ, a ≠ 0 → b ≠ 0 → (![a, a, b] ∈ VT Tex ↔ (a ^ 2) ^ 2 + 2 * a ^ 2 * b ^ 2 = 1 ∧ (b ^ 2) ^ 2 + 2 * (a ^ 2) ^ 2 = 1)) ∧
    (∀ X Z : ℂ, (Z ^ 2 + 2 * X ^ 2) - (X ^ 2 + 2 * X * Z) = (X - Z) ^ 2) ∧
    (∀ s : ℂ, 3 * s ^ 4 = 1 → eval ![s ^ 2, s ^ 2] curve = 0 ∧ eval ![s ^ 2, s ^ 2] (pderiv 0 curve) = 4 * s ^ 2 ∧ eval ![s ^ 2, s ^ 2] (pderiv 1 curve) = 2 * s ^ 2 ∧ s ^ 2 ≠ 0 ∧
      eval ![s ^ 2, s ^ 2] (pderiv 0 curve) + eval ![s ^ 2, s ^ 2] (pderiv 1 curve) ≠ 0) ∧
    ∀ s : ℂ, 3 * s ^ 4 = 1 → mult (resT B2 A2 Tex) (A2 *ᵥ ![s, s, s]) = 2 ∧ mult (resT B1 A1 Tex) (A1 *ᵥ ![s, s, s]) = 1
```

Formal text:

```lean
theorem example_coefficient (a s : ℂ) (hs : s ≠ 0) :
    let T : Fin 3 → MvPolynomial (Fin 3) ℂ := ![X 0 ^ 5 + C a * X 0 * X 1 ^ 2 * X 2 ^ 2, X 1 ^ 5 + C a * X 1 * X 0 ^ 2 * X 2 ^ 2, X 2 ^ 5 + C a * X 2 * X 0 ^ 2 * X 1 ^ 2]
    (![s, s, s] ∈ VT T ↔ (1 + a) * s ^ 4 = 1) ∧ (∀ v : Fin 3 → ℂ, v 0 + v 1 + v 2 = 0 → J T ![s, s, s] *ᵥ v = ((5 - a) * s ^ 4) • v) ∧
    (![s, s, s] ∈ VT T → ((5 - a) * s ^ 4 = 1 ↔ a = 2))
```

Formal text:

```lean
theorem example_points :
    (∀ w : W4, w ∈ S3 ↔ ∃ σ : Equiv.Perm (Fin 3), ∀ x i, (C86.cM W4 w *ᵥ x) i = x (σ i)) ∧
    ∀ c : W4, NCCount.IsCoxeterElt W4 c →
      (∃ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' ∧ IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) ∧
      ∀ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' → IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ →
        ∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = x}.ncard = 4
```

Formal text:

```lean
theorem example_subgroups {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    (∃ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' ∧ IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) ∧
    ∀ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' → IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ →
      (∀ H : Subgroup W4, H ≤ S3 →
        (Nat.card H = 1 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 4) ∧
        (Nat.card H = 2 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 2) ∧
        (Nat.card H = 3 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 1) ∧
        (Nat.card H = 6 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 1)) ∧
      ∀ i j : Fin 3, i ≠ j → ∃! w : W4, (∀ x l, (C86.cM W4 w *ᵥ x) l = x (Equiv.swap i j l)) ∧
        {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 w) a = a}.ncard = 2
```

Differences and notes:

- `example_rank_three`: the sentences on the group, the system, the 77 fixed points, the multiplicities, the plane `x = y` and the line `x = y = z`. `example_points`: each of the 16 points is the image of four parking functions, and `S3` is the group of the permutations of the coordinates. `example_coefficient`: the sentence after the example.
- The differential is stated at `(0,0,z)` and `(0,y,z)`. For the points with the coordinates in another order the statement is that it has no eigenvalue 1 and that the multiplicity is 1.
- The steps inside the printed proof (the product of the three equations, the differences of the equations) have no separate statement. "Smooth and transverse" is stated with the two partial derivatives in the coordinates `X`, `Z`.
- "No such example in rank one or two": each system of degree `h + 1` in these ranks is reduced.
- `example_subgroups`: each subgroup of `S3` of order 1, 2, 3, 6 fixes 4, 2, 1, 1 of the four parking functions, and each of the three transpositions fixes 2. `example_marks` has these counts for one subgroup of order 2 only.
- Reader, for `example_subgroups` alone: WEAKER than the printed paragraph. The counts are there. Missing in it are the stabilizer of `v` (`stab_S3`), the transitive action on three of the four (`example_triple`) and the four parking functions over each of the 16 points (`example_points`).

## Proposition 2.2

Printed text:

> Let $W = S_4$ be the group of Example 2.1, and let $k = 1$. The homogeneous equivariant maps of degree $5$, together with the zero map, are the maps $T = (T_1,T_2,T_3)$ with
> \[ T_1 = x\bigl(\alpha x^4 + \beta x^2(y^2+z^2) + \gamma(y^4+z^4) + \delta y^2z^2\bigr), \qquad \alpha,\beta,\gamma,\delta \in \mathbb C, \]
> where $T_2$ and $T_3$ come from $T_1$ by exchanging $x$ with $y$ and $x$ with $z$. Let $T$ be a system, and put $p = \alpha-\gamma$ and $q = \beta-\delta$. Then $p \ne 0$, and:
> (1) If $(p+q)(2p+q) \ne 0$, then $T$ is reduced and has $125$ fixed points.
> (2) If $p+q = 0$, then $T$ has $77$ fixed points: $53$ are simple, and $24$ have multiplicity three.
> (3) If $2p+q = 0$, then $T$ has $77$ fixed points: $61$ are simple, and $16$ have multiplicity four.
> Let $\mathcal A$ be the space of all these maps, and let $\mathcal S \subset \mathcal A$ be the set of the systems. The set of the systems that are not reduced has exactly two irreducible components. They are the sets of the systems in the hyperplanes $p+q = 0$ and $2p+q = 0$ of $\mathcal A$, and they are disjoint. For $v = (1,1,1)$ every $T \in \mathcal A$ satisfies $T(v) = \lambda v$ with a number $\lambda$, and the second hyperplane is the set of all $T \in \mathcal A$ for which $dT(v)$ is multiplication by $\lambda$ on the plane orthogonal to $v$.

Printed text after the proposition: "In particular, $77$ is the least number of fixed points of a system for $S_4$ and $k = 1$."

Status: proved. Lean: `StrongParking.LevelOneS4.equivariant_maps`, `StrongParking.LevelOneS4.fixed_points`, `StrongParking.LevelOneS4.multiplicities`, `StrongParking.LevelOneS4.components`; for the sentence after the proposition `StrongParking.LevelOneS4.least_number`.

In `Remarks/AllSystemsS4.lean` (`T4 α β γ δ` is the map of the first display, `VT T` the set of the fixed points, `mult T x` the multiplicity, `HomW W4 5` the space of the equivariant maps of degree 5):

```lean
theorem equivariant_maps :
    (∀ T : Fin 3 → MvPolynomial (Fin 3) ℂ, T ∈ EqMaps (P6R95.cx W4) 5 ↔ ∃ α β γ δ, T = T4 α β γ δ) ∧
    ∀ α β γ δ x y z : ℂ, (fun i => eval ![x, y, z] (T4 α β γ δ i)) =
      ![x * (α * x ^ 4 + β * x ^ 2 * (y ^ 2 + z ^ 2) + γ * (y ^ 4 + z ^ 4) + δ * y ^ 2 * z ^ 2),
        y * (α * y ^ 4 + β * y ^ 2 * (x ^ 2 + z ^ 2) + γ * (x ^ 4 + z ^ 4) + δ * x ^ 2 * z ^ 2),
        z * (α * z ^ 4 + β * z ^ 2 * (y ^ 2 + x ^ 2) + γ * (y ^ 4 + x ^ 4) + δ * y ^ 2 * x ^ 2)]
theorem fixed_points {α β γ δ : ℂ} (hT : IsSystem (P6R95.cx W4) 5 (T4 α β γ δ)) :
    let p := α - γ
    let q := β - δ
    p ≠ 0 ∧
    ((p + q) * (2 * p + q) ≠ 0 → PaperP.Reduced (T4 α β γ δ) ∧ (∀ x ∈ VT (T4 α β γ δ), mult (T4 α β γ δ) x = 1) ∧ (VT (T4 α β γ δ)).ncard = 125) ∧
    (p + q = 0 → (VT (T4 α β γ δ)).ncard = 77) ∧ (2 * p + q = 0 → (VT (T4 α β γ δ)).ncard = 77) ∧
    ((VT (T4 α β γ δ)).ncard = 77 ↔ p + q = 0 ∨ 2 * p + q = 0)
theorem least_number :
    (∀ T, IsSystem (P6R95.cx W4) 5 T → (VT T).ncard = 125 ∨ (VT T).ncard = 77) ∧ (∃ T, IsSystem (P6R95.cx W4) 5 T ∧ (VT T).ncard = 77) ∧
    ∃ T, IsSystem (P6R95.cx W4) 5 T ∧ (VT T).ncard = 125
theorem multiplicities {α β γ δ : ℂ} (hT : IsSystem (P6R95.cx W4) 5 (T4 α β γ δ)) :
    let p := α - γ
    let q := β - δ
    let T := T4 α β γ δ
    (p + q = 0 → {x | x ∈ VT T ∧ mult T x = 1}.ncard = 53 ∧ {x | x ∈ VT T ∧ mult T x = 3}.ncard = 24 ∧ ∀ x ∈ VT T, (mult T x = 1 ∨ mult T x = 3) ∧ (mult T x = 3 ↔ Bad x)) ∧
    (2 * p + q = 0 → {x | x ∈ VT T ∧ mult T x = 1}.ncard = 61 ∧ {x | x ∈ VT T ∧ mult T x = 4}.ncard = 16 ∧ ∀ x ∈ VT T, (mult T x = 1 ∨ mult T x = 4) ∧ (mult T x = 4 ↔ ∀ i, x i ≠ 0))
theorem components :
    let S : Set (HomW W4 5) := {T | IsSys W4 5 T.1}
    let N : Set (HomW W4 5) := {T | IsSys W4 5 T.1 ∧ ¬ Reduced T.1}
    let C1 : Set (HomW W4 5) := {T | T ∈ S ∧ L1 T = 0}
    let C2 : Set (HomW W4 5) := {T | T ∈ S ∧ L2 T = 0}
    (∀ (T : HomW W4 5) (α β γ δ : ℂ), T.1 = T4 α β γ δ → L1 T = (α - γ) + (β - δ) ∧ L2 T = 2 * (α - γ) + (β - δ)) ∧
    ZOpen S ∧ N = C1 ∪ C2 ∧ L1 ≠ 0 ∧ L2 ≠ 0 ∧ LinearMap.ker L1 ≠ LinearMap.ker L2 ∧ Disjoint C1 C2 ∧
    (∀ Z : Set (HomW W4 5), (Irr Z ∧ Z ⊆ N ∧ ∀ Z', Irr Z' → Z' ⊆ N → Z ⊆ Z' → Z' = Z) ↔ Z = C1 ∨ Z = C2) ∧
    (∃ T ∈ C1, T.1 = NewSecond.T1) ∧ (∃ T ∈ C2, T.1 = Tex) ∧
    ∀ T : HomW W4 5, ∃ l : ℂ, (∀ i, eval ![1, 1, 1] (T.1 i) = l * (![1, 1, 1] : Fin 3 → ℂ) i) ∧
      ∀ u : Fin 3 → ℂ, ![1, 1, 1] ⬝ᵥ u = 0 → (Matrix.of fun i j => eval ![1, 1, 1] (pderiv j (T.1 i))) *ᵥ u = (l + 2 * L2 T) • u
```

Differences and notes:

- Reader: `equivariant_maps` SAME as the first sentence. `fixed_points` SAME as `p ≠ 0` and the numbers in (1) to (3). `multiplicities` STRONGER than the multiplicities in (2) and (3): it also says which points are the multiple ones. `components` SAME as the last three sentences. `least_number` STRONGER than the sentence after the proposition: 125 and 77 are the only numbers, and both occur.
- The space of the equivariant maps includes the map 0, as the print says. "Reduced" is `PaperP.Reduced`: 1 is not an eigenvalue of the differential at a fixed point; `fixed_points` also states that all multiplicities are 1.
- An irreducible component is a maximal irreducible subset. `L1` and `L2` are the linear forms `p + q` and `2p + q` on the space of the equivariant maps.
- The last sentence of the print is the last clause of `components`: `T(v) = l v` and `dT(v)u = (l + 2(2p+q)) u` for all `u` orthogonal to `v`. So `dT(v)` is the multiplication by `l` on this plane exactly when `2p+q = 0`.
- In (1) the print counts the 125 points, and then Bezout's theorem says that they are simple. Lean shows with the differential that they are simple, and then Bezout's theorem gives the number. No published theorem is a hypothesis.

## Theorem 3.1

Printed text:

> Let $W$ satisfy (D), let $k \ge 1$, and let $\omega$ be a primitive root of unity of order $kh$. Let $c \in W$ have a regular eigenvector of eigenvalue $\omega^{-k}$. Then $\ell(c) = \operatorname{rk}(1-c) = n$, and the following statements hold.
>
> **(1)** There is a reduced system of degree $kh+1$.
>
> **(2)** Let $T$ be any reduced system of degree $kh+1$. Then $T$ has exactly $(kh+1)^n$ fixed points, and there is a bijection $V^T \to \mathrm{Park}_c(k)$ that commutes with $W$ and carries multiplication by $\omega$ to $g$.
>
> **(3)** Let the generator of a cyclic group $C_{kh}$ of order $kh$ act on $V$ as $\omega$ and on $\mathrm{Park}_c(k)$ as $g$. Then every subgroup $L$ of $W \times C_{kh}$ fixes exactly $(kh+1)^{\dim V^L}$ elements of $\mathrm{Park}_c(k)$. In particular $wg^j$ fixes $(kh+1)^{\dim\ker(w - \omega^{-j})}$ elements, for $w \in W$ and $j \in \mathbb Z$.

Status: proved. Lean: `StrongParking.theorem_main`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem theorem_main (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : HasReg W (ω ^ (m + 1))⁻¹ c) :
    (rlen c = n ∧ (1 - mat c).rank = n) ∧
    (∃ T, IsSys W ((m + 1) * h + 1) T ∧ IsRed T) ∧
    (∀ T, IsSys W ((m + 1) * h + 1) T → IsRed T → (FixT T).Finite ∧ (FixT T).ncard = ((m + 1) * h + 1) ^ n ∧
      ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (FixT T) (LPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ FixT T, mat w *ᵥ x ∈ FixT T ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        ∀ x ∈ FixT T, ω • x ∈ FixT T ∧ Φ (ω • x) = rotG c (Φ x)) ∧
    (∀ a ∈ LPark c (m + 1), rotG c a ∈ LPark c (m + 1) ∧ (rotG c)^[(m + 1) * h] a = a ∧ ∀ w : W, Ract w a ∈ LPark c (m + 1) ∧ rotG c (Ract w a) = Ract w (rotG c a)) ∧
    (∀ L : Subgroup (W × Multiplicative (ZMod ((m + 1) * h))),
      Set.ncard {a | a ∈ LPark c (m + 1) ∧ ∀ g ∈ L, Ract g.1 ((rotG c)^[(Multiplicative.toAdd g.2).val] a) = a} = ((m + 1) * h + 1) ^ finrank ℂ (VL ω L)) ∧
    ∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ LPark c (m + 1) ∧ Ract w ((rotG c)^[(j : ZMod ((m + 1) * h)).val] a) = a} =
      ((m + 1) * h + 1) ^ finrank ℂ (LinearMap.ker (mat w - ω ^ (-j) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin)
```

Differences and notes:

- (D) is the hypothesis `IsDuality W h`: the degrees and the codegrees add up to `h` for some order of the two lists.
- `HasReg` is the hypothesis on the regular eigenvector.
- `k = m + 1` in the rotation; the parts are the parts of the print.
- Second proof: `ShortProofs.S3_1.theorem_main_short` in `ShortProofs/S3_1.lean`, with the same statement. It follows the printed proof, except that part (1) for `W` itself uses that Step 1 needs only some regular eigenvector; the text carries the system back.

## Lemma 4.1

Printed text:

> Let $x \in V$.
>
> **(1)** The vectors $\xi_1(x), \ldots, \xi_n(x)$ span $V^{W_x}$.
>
> **(2)** $J(x)$ is injective on $V^{W_x}$, and the image of $J(x)$ is $J(x)V^{W_x}$.
>
> In particular the vectors $\xi_j(x)$ are a basis of $V$ if and only if $W_x = 1$, and $J(x)$ is invertible if and only if $W_x = 1$.

Status: proved. Lean: `StrongParking.lemma_average`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_average (hfin : Finite W) (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) (x : Fin n → ℂ) :
    Submodule.span ℂ (Set.range fun j => fun s => eval x (θ j s)) = VW W x ∧
    (∀ u ∈ VW W x, Jac f x *ᵥ u = 0 → u = 0) ∧
    LinearMap.range (Jac f x).mulVecLin = (VW W x).map (Jac f x).mulVecLin ∧
    ((LinearIndependent ℂ fun j => fun s => eval x (θ j s)) ∧ Submodule.span ℂ (Set.range fun j => fun s => eval x (θ j s)) = ⊤ ↔ Free W x) ∧
    (IsUnit (Jac f x) ↔ Free W x)
```

Differences and notes:

- Reader, statement against the print: STRONGER, as the next note says.
- Stronger than the print: `W` is any finite group with basic invariants and basic fields. The Lean statement asks neither for (D) nor for irreducibility.

## Lemma 4.2

Printed text:

> $d_i < h$ and $0 < d^{\ast}_i < h$ for $i < n$, and $d^{\ast}_n = 0$. The field $\xi_n$ is a constant multiple of the identity $x \mapsto x$.

Status: proved. Lean: `StrongParking.lemma_codeg`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_codeg (S : Setting W f d θ ds last h) :
    (∀ i, i < last → d i < h ∧ 0 < ds i ∧ ds i < h) ∧ ds last = 0 ∧ ∃ μ : ℂ, ∀ x, (fun s => eval x (θ last s)) = μ • x
```

Differences and notes:

- Reader, statement against the print: SAME.
- `Setting` holds the standing data of Section 4: basic invariants, basic fields, the degrees in increasing order, and the condition (D). `M0` and `M1` are the matrices of (4.2).

## Lemma 4.3

Printed text:

> Every $v \in V$ with $\pi(v) = e_n$ is regular.

Status: proved. Lean: `StrongParking.lemma_regular`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_regular (S : Setting W f d θ ds last h) (v : Fin n → ℂ) (hv : Pm f v = en last) : Regular W v
```

Differences and notes:

- Reader, statement against the print: SAME.
- `Setting` holds the standing data of Section 4: basic invariants, basic fields, the degrees in increasing order, and the condition (D). `M0` and `M1` are the matrices of (4.2).

## Lemma 4.4

Printed text:

> Let $\zeta'$ be a primitive root of unity of order $h$. The elements of $W$ that have a regular eigenvector of eigenvalue $\zeta'$ exist, and they form one conjugacy class. If $c'$ is such an element and $v$ is such an eigenvector of $c'$, then $f_i(v) = 0$ for $i < n$, $f_n(v) \ne 0$, and the eigenvalues of $c'$ are $\zeta'^{\,1-d_1}, \ldots, \zeta'^{\,1-d_n}$. In particular $\operatorname{rk}(1-c') = n$.

Status: proved. Lean: `StrongParking.lemma_springer`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_springer (S : Setting W f d θ ds last h) {z : ℂ} (hz : IsPrimitiveRoot z h) :
    (∃ c : W, HasReg W z c ∧ ∀ c' : W, HasReg W z c' ↔ IsConj c c') ∧
    ∀ (c' : W) (v : Fin n → ℂ), Regular W v → mat c' *ᵥ v = z • v →
      (∀ i, i < last → eval v (f i) = 0) ∧ eval v (f last) ≠ 0 ∧ (mat c').charpoly = ∏ i, (Polynomial.X - Polynomial.C (z ^ (1 - (d i : ℤ)))) ∧ (1 - mat c').rank = n
```

Differences and notes:

- Reader, statement against the print: SAME. The eigenvalues are given with their multiplicity, by the characteristic polynomial.
- The Lean statement also holds the properties of the eigenvector that the print lists: the values of the basic invariants at `v`.
- `Setting` holds the standing data of Section 4: basic invariants, basic fields, the degrees in increasing order, and the condition (D). `M0` and `M1` are the matrices of (4.2).

## Lemma 4.5

Printed text:

> Let the primitive root of unity $\zeta'$ of order $h$ be an eigenvalue of $w \in W$. Then $\ker(w-\zeta')$ is a line spanned by a regular vector.

Status: proved. Lean: `StrongParking.eigen_line`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem eigen_line (S : Setting W f d θ ds last h) {z : ℂ} (hz : IsPrimitiveRoot z h) {w : W} (hw : ∃ x : Fin n → ℂ, x ≠ 0 ∧ mat w *ᵥ x = z • x) :
    finrank ℂ (LinearMap.ker (mat w - z • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) = 1 ∧
    ∃ v, Regular W v ∧ LinearMap.ker (mat w - z • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin = Submodule.span ℂ {v}
```

Differences and notes:

- Reader, statement against the print: SAME.
- "Line" is dimension 1. `Regular W v` says that `v` lies on no mirror.

## Lemma 4.6

Printed text:

> The determinant of $M_1$ is a nonzero constant. Put
>
> $$E(x) \coloneqq \bigl(\xi_1(x) \mid \cdots \mid \xi_n(x)\bigr)\,M_1(\pi(x))^{-1}, \qquad U(s) \coloneqq M(s)M_1(s)^{-1} .$$
>
> These are matrices of polynomials on $V$ and on $\mathbb C^n$. Let $I$ be the identity matrix of size $n$. For $x \in V$, $w \in W$, $s \in \mathbb C^n$, $t \in \mathbb C$ and $\lambda \in \mathbb C^*$, with $S_\lambda \coloneqq \operatorname{diag}(\lambda^{d_1}, \ldots, \lambda^{d_n})$,
>
> $$J(x)E(x) = U(\pi(x)), \qquad U(s + te_n) = U(s) + tI, \tag{4.3}$$
>
> $$E(wx) = wE(x), \quad E(\lambda x) = \lambda^{h+1}E(x)S_\lambda^{-1}, \quad U(\lambda * s) = \lambda^hS_\lambda U(s)S_\lambda^{-1}, \tag{4.4}$$
>
> $$x = h\,E(x)e_n . \tag{4.5}$$
>
> The columns of $E(x)$ span $V^{W_x}$, and $\det U(s) = 0$ if and only if $s \in \mathcal D$.

Status: proved. Lean: `StrongParking.lemma_linear`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_linear (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) :
    (∃ a : ℂ, a ≠ 0 ∧ M1.det = C a) ∧
    (∃ Ep, ∀ x, Em f θ M1 x = evm Ep x) ∧ (∃ Up, ∀ s, Um last M0 M1 s = evm Up s) ∧
    (∀ x, Jac f x * Em f θ M1 x = Um last M0 M1 (Pm f x)) ∧
    (∀ (s : Fin n → ℂ) (t : ℂ), Um last M0 M1 (s + t • en last) = Um last M0 M1 s + t • 1) ∧
    (∀ (w : W) x, Em f θ M1 (mat w *ᵥ x) = mat w * Em f θ M1 x) ∧
    (∀ (l : ℂ), l ≠ 0 → ∀ x, Em f θ M1 (l • x) = l ^ (h + 1) • (Em f θ M1 x * (Sl d l)⁻¹)) ∧
    (∀ (l : ℂ), l ≠ 0 → ∀ s, Um last M0 M1 (wsc d l s) = l ^ h • (Sl d l * Um last M0 M1 s * (Sl d l)⁻¹)) ∧
    (∀ x, x = (h : ℂ) • (Em f θ M1 x *ᵥ en last)) ∧
    (∀ x, Submodule.span ℂ (Set.range (Em f θ M1 x)ᵀ) = VW W x) ∧
    ∀ s, (Um last M0 M1 s).det = 0 ↔ s ∈ Disc W f
```

Differences and notes:

- Reader, statement against the print: SAME.
- `Setting` holds the standing data of Section 4: basic invariants, basic fields, the degrees in increasing order, and the condition (D). `M0` and `M1` are the matrices of (4.2).

## Example 4.7

Printed text:

> We follow one example through Sections 4 to 8. Let $W = S_3$ and $n = 2$. So $h = 3$ and $\zeta = e^{2\pi i/3}$. The degrees are $2, 3$ and the codegrees are $1, 0$. In suitable coordinates $(z,w)$ of $V$ the group consists of the rotations $(z,w) \mapsto (\zeta^jz, \zeta^{-j}w)$ and of the reflections $s_l(z,w) = (\zeta^{-l}w, \zeta^lz)$ with $j, l \in \mathbb Z/3$. Take
>
> $$f_1 = zw, \qquad f_2 = -(z^3+w^3), \qquad \xi_1 = -(w^2, z^2), \qquad \xi_2 = \tfrac13(z,w) .$$
>
> The fields $\xi_1$ and $\xi_2$ are multiples of $\operatorname{grad} f_2$ and $\operatorname{grad} f_1$. By (4.2), $M_1 = I$. So $E(x) = (\xi_1(x) \mid \xi_2(x))$ and
>
> $$U(s) = \begin{pmatrix} s_2 & \frac23s_1 \\ 6s_1^2 & s_2 \end{pmatrix} .$$

Status: proved. Lean: `StrongParking.ExampleS3.example_U`. File: `ExampleS3.lean`.

Formal text:

```lean
theorem example_U :
    -- the group: the rotations and the reflections `s_l`; it is `S_3`
    (∀ g : GL (Fin 2) ℂ, g ∈ Dih 3 ↔ (∃ j : ℤ, ∀ z w : ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![z, w] = ![ze 3 ^ j * z, ze 3 ^ (-j) * w]) ∨
      ∃ l : ℤ, ∀ z w : ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![z, w] = ![ze 3 ^ (-l) * w, ze 3 ^ l * z]) ∧
    Nonempty (Dih 3 ≃* Equiv.Perm (Fin 3)) ∧
    (∀ g : Dih 3, IsRefl g ↔ ∃ l : ℤ, ∀ z w : ℂ, mat g *ᵥ ![z, w] = ![ze 3 ^ (-l) * w, ze 3 ^ l * z]) ∧
    -- the basic invariants, the basic fields, the degrees `2, 3`, the codegrees `1, 0`, `h = 3`
    Setting (Dih 3) (fD 3) ![2, 3] (θD 3) ![1, 0] 1 3 ∧
    (∀ z w : ℂ, eval ![z, w] (fD 3 0) = z * w ∧ eval ![z, w] (fD 3 1) = -(z ^ 3 + w ^ 3) ∧
      (fun i => eval ![z, w] (θD 3 0 i)) = -![w ^ 2, z ^ 2] ∧ (fun i => eval ![z, w] (θD 3 1 i)) = (1 / 3 : ℂ) • ![z, w]) ∧
    -- `ξ_1 = (1/3) grad f_2`, `ξ_2 = (1/3) grad f_1` for the invariant form `(x, y) = x_1 y_2 + x_2 y_1`
    (∀ (g : Dih 3) (x y : Fin 2 → ℂ), (mat g *ᵥ x) 0 * (mat g *ᵥ y) 1 + (mat g *ᵥ x) 1 * (mat g *ᵥ y) 0 = x 0 * y 1 + x 1 * y 0) ∧
    (∀ x y : Fin 2 → ℂ, eval x (θD 3 0 0) * y 1 + eval x (θD 3 0 1) * y 0 = 1 / 3 * (eval x (pderiv 0 (fD 3 1)) * y 0 + eval x (pderiv 1 (fD 3 1)) * y 1) ∧
      eval x (θD 3 1 0) * y 1 + eval x (θD 3 1 1) * y 0 = 1 / 3 * (eval x (pderiv 0 (fD 3 0)) * y 0 + eval x (pderiv 1 (fD 3 0)) * y 1)) ∧
    -- the matrices `M_1`, `E` and `U`
    (∃ M0 M1, IsPencil (fD 3) (θD 3) 1 M0 M1) ∧
    ∀ M0 M1, IsPencil (fD 3) (θD 3) 1 M0 M1 → M1 = 1 ∧ (∀ x, Em (fD 3) (θD 3) M1 x = Matrix.of fun i j => eval x (θD 3 j i)) ∧
      ∀ s, Um 1 M0 M1 s = !![s 1, 2 / 3 * s 0; 6 * s 0 ^ 2, s 1]
```

Differences and notes:

- The group is given in the printed coordinates; that it is `S_3` is stated as an isomorphism with the permutations of three letters. The indices `j` and `l` are integers, and not residues modulo 3.
- "Multiples of grad": `ξ_1 = (1/3) grad f_2` and `ξ_2 = (1/3) grad f_1` for the invariant form `x_1 y_2 + x_2 y_1`.
- The matrices `M_0`, `M_1` exist, and `M_1`, `E` and `U` are the printed ones for each such pair. The sentence "We follow one example" makes no claim.

## Lemma 4.8

Printed text:

> Let $s \in \mathbb C^n$. For every root $t$ of $s$ let $x_t \in V$ be a point over $s + te_n$, let $r_t \coloneqq n - \dim V^{W_{x_t}}$, and let $w_t \in W$ be the monodromy of $\pi$ along a small positive circle around $t$ in the line $s + \mathbb C e_n$.
>
> **(1)** $r_t = m_t$ for every root $t$.
>
> **(2)** $w_t$ is conjugate to an element of $W_{x_t}$, and $\operatorname{rk}(1-w_t) = \ell(w_t) = m_t$.
>
> **(3)** The set $\mathcal U$ of points of $\mathbb C^n$ with $n$ distinct roots is the complement of an algebraic hypersurface or is $\mathbb C^n$. It is open, dense and connected, and $\mathcal U + \mathbb C e_n = \mathcal U$.
>
> **(4)** $\ell(c) = \operatorname{rk}(1-c) = n$.

Status: proved. Lean: `StrongParking.lemma_monodromy_one`, `StrongParking.lemma_monodromy_two`, `StrongParking.lemma_monodromy_three`, `StrongParking.lemma_monodromy_four`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem lemma_monodromy_one (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) (t : ℂ) (x : Fin n → ℂ) (hx : Pm f x = s + t • en last) :
    n - finrank ℂ (VW W x) = (Rm last M0 M1 s).count t
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem lemma_monodromy_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) (t : ℂ) (xt : Fin n → ℂ) (hxt : Pm f xt = s + t • en last) {r : ℝ} (hr : SmallR W f last s t r) :
    (∃ γ, IsCirc f last s t r γ) ∧ ∀ γ, IsCirc f last s t r γ → (∃! w : W, γ (2 * Real.pi) = mat w *ᵥ γ 0) ∧
      ∀ w : W, γ (2 * Real.pi) = mat w *ᵥ γ 0 → (∃ g : W, mat (g * w * g⁻¹) *ᵥ xt = xt) ∧ (1 - mat w).rank = (Rm last M0 M1 s).count t ∧ rlen w = (Rm last M0 M1 s).count t
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem lemma_monodromy_three (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) :
    (∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧ Ug last M0 M1 = {s | eval s g ≠ 0}) ∧ IsOpen (Ug last M0 M1) ∧ Dense (Ug last M0 M1) ∧ IsConnected (Ug last M0 M1) ∧
    ∀ (s : Fin n → ℂ) (a : ℂ), s ∈ Ug last M0 M1 → s + a • en last ∈ Ug last M0 M1
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem lemma_monodromy_four (S : Setting W f d θ ds last h) {c : W} (hc : HasReg W (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ c) : rlen c = n ∧ (1 - mat c).rank = n
```

Differences and notes:

- One Lean theorem for each of the four parts.
- (1) For a number `t` that is not a root both sides are 0.
- (2) The circle and its lift are written as functions of the angle.
- Second proof: `ShortProofs.S4_8.lemma_monodromy_one_short`, `ShortProofs.S4_8.lemma_monodromy_two_short`, `ShortProofs.S4_8.lemma_monodromy_three_short`, `ShortProofs.S4_8.lemma_monodromy_four_short` in `ShortProofs/S4_8.lean`, with the same statements. They follow the printed proof, with two differences: the limit of the lifted circles at the centre takes the place of the invariant ball, and a transcendence degree takes the place of the count of monomials.

## Corollary 4.9

Printed text:

> For every $s \in \mathbb C^n$ the matrix $U(s)$ is diagonalizable, and for every root $t$ of $s$ the dimension of $\ker(U(s)+tI)$ is the multiplicity $m_t$.

Status: proved. Lean: `StrongParking.NewInterval.diagonalizable` (file `Remarks/IntervalOrdersAndRoots.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem diagonalizable (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) :
    (∃ (Q : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ), IsUnit Q.det ∧ Um last M0 M1 s * Q = Q * diagonal fun i => -(t i)) ∧
    ∀ t : ℂ, finrank ℂ (LinearMap.ker (Um last M0 M1 s + t • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) = (Rm last M0 M1 s).count t
```

Differences and notes:

- Reader: `diagonalizable` SAME.
- `Setting` holds the basic invariants `f`, the basic fields `θ` and the condition (D), and `IsPencil` the matrices of Section 4; `Um` is `U(s)`. `Rm s` is the multiset of the roots of `s`.
- For a number `t` that is not a root both sides of the second clause are 0.

## Example 4.10

Printed text:

> In Example 4.7, $\det(U(s)+tI) = (t+s_2)^2 - 4s_1^3$. So $\mathcal D$ is the curve $s_2^2 = 4s_1^3$, and the two roots of $s$ are $-s_2 \pm 2s_1^{3/2}$. If $s_1 \ne 0$, the roots are different, and their monodromies are reflections. If $s_1 = 0$, then $-s_2$ is a root of multiplicity $2$, and its monodromy is conjugate to $c^{-1}$.

Status: proved. Lean: `StrongParking.ExampleS3.example_roots`. File: `ExampleS3.lean`.

Formal text:

```lean
theorem example_roots {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    (∀ (s : Fin 2 → ℂ) (t : ℂ), (Um 1 M0 M1 s + t • 1).det = (t + s 1) ^ 2 - 4 * s 0 ^ 3) ∧
    Disc (Dih 3) (fD 3) = {s | s 1 ^ 2 = 4 * s 0 ^ 3} ∧
    (∀ (s : Fin 2 → ℂ) (r : ℂ), r ^ 2 = s 0 ^ 3 → Rm 1 M0 M1 s = {-s 1 + 2 * r, -s 1 - 2 * r} ∧
      ∀ t, IsRt (Dih 3) (fD 3) 1 s t ↔ t = -s 1 + 2 * r ∨ t = -s 1 - 2 * r) ∧
    (∀ s : Fin 2 → ℂ, s 0 ≠ 0 → (∀ r : ℂ, r ^ 2 = s 0 ^ 3 → -s 1 + 2 * r ≠ -s 1 - 2 * r) ∧
      ∀ t, IsRt (Dih 3) (fD 3) 1 s t → ∀ ρ, SmallR (Dih 3) (fD 3) 1 s t ρ → (∃ γ, IsCirc (fD 3) 1 s t ρ γ) ∧
        ∀ γ, IsCirc (fD 3) 1 s t ρ γ → ∃ w : Dih 3, γ (2 * Real.pi) = mat w *ᵥ γ 0 ∧ (∀ w' : Dih 3, γ (2 * Real.pi) = mat w' *ᵥ γ 0 → w' = w) ∧ IsRefl w) ∧
    ∀ s : Fin 2 → ℂ, s 0 = 0 → Rm 1 M0 M1 s = {-s 1, -s 1} ∧
      ∀ (c : Dih 3) (v : Fin 2 → ℂ), mat c *ᵥ v = (ze 3)⁻¹ • v → Pm (fD 3) v = en 1 →
        ∀ ρ, SmallR (Dih 3) (fD 3) 1 s (-s 1) ρ → (∃ γ, IsCirc (fD 3) 1 s (-s 1) ρ γ) ∧
          ∀ γ, IsCirc (fD 3) 1 s (-s 1) ρ γ → ∃ w : Dih 3, γ (2 * Real.pi) = mat w *ᵥ γ 0 ∧ (∀ w' : Dih 3, γ (2 * Real.pi) = mat w' *ᵥ γ 0 → w' = w) ∧ IsConj w c⁻¹
```

Differences and notes:

- Reader, statement against the print: SAME.
- The hypothesis is that `M0`, `M1` are the matrices of (4.2); they exist by Example 4.7.
- `2 s_1^(3/2)` is `2r` for each `r` with `r^2 = s_1^3`. The monodromy is stated with a lift of a small circle, as in Lemma 4.8; it exists and is unique.
- For `s_1 = 0` the statement is for each `c` in `W` and `v` with `c v = ζ^(-1) v` and `π(v) = e_2`. Example 6.7 gives such a pair.

## Lemma 5.1

Printed text:

> $\Lambda$ and $F$ are finite polynomial maps, $\Lambda_i$ is weighted homogeneous of weight $ih$, and $0$ is the only zero of $\Lambda$ and of $F$.

Status: proved. Lean: `StrongParking.lemma_finite`, `ComplexParking.Printed.ll_exists` (file `Library/ParkingSpace/RootSpeed.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem lemma_finite (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) :
    (IsFinMap Λ ∧ IsFinMap (Ff f Λ)) ∧ (∀ i : Fin n, (Λ i).IsWeightedHomogeneous d (((i : ℕ) + 1) * h)) ∧ (∀ s, Pm Λ s = 0 ↔ s = 0) ∧ ∀ x, Pm (Ff f Λ) x = 0 ↔ x = 0
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem ll_exists (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) : ∃! Λ : Fin n → MvPolynomial (Fin n) ℂ, IsLL last M0 M1 Λ
```

Differences and notes:

- Reader, statement against the print: `lemma_finite` alone has a part of the print (PARTLY); together with `ComplexParking.Printed.ll_exists`, SAME.
- `lemma_finite` takes the polynomials `Λ_i` as given (`hΛ`). `ComplexParking.Printed.ll_exists` (file `Library/ParkingSpace/RootSpeed.lean`) proves that exactly one such family of polynomials exists, so that `Λ` is a polynomial map. The two theorems together are the lemma; `CLAIMS.tsv` lists both.
- "Finite" is written as: the ring of all polynomials is a finitely generated module over the ring that the coordinates of the map generate. The printed proof uses the word in this sense.

## Lemma 5.2

Printed text:

> **(1)** $B_\psi$ is $0$ at the point of the elementary symmetric functions of $t_1, \ldots, t_n$ if and only if $\psi(t_j) = 0$ for every $j$.
>
> **(2)** For $m \ge 0$ the field $A_m$ moves each root $t$ with the speed $t^m$, that is, $d\Lambda_s\,A_m(s) = B_{t^m}(\Lambda(s))$ for every $s \in \mathbb C^n$.

Status: proved. Lean: `StrongParking.lemma_speed_one`, `StrongParking.lemma_speed_two`.

Formal text:

```lean
variable {n : ℕ}
theorem lemma_speed_one {ψ : Polynomial ℂ} {B : Fin n → MvPolynomial (Fin n) ℂ} (hB : IsBf ψ B) (t : Fin n → ℂ) : (∀ i, eval (esv t) (B i) = 0) ↔ ∀ j, ψ.eval (t j) = 0
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem lemma_speed_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) (m : ℕ)
    {B : Fin n → MvPolynomial (Fin n) ℂ} (hB : IsBf (Polynomial.X ^ m) B) (s : Fin n → ℂ) : dT Λ s *ᵥ Am last M0 M1 m s = fun i => eval (Pm Λ s) (B i)
```

Differences and notes:

- Reader, statement against the print: SAME. The polynomials `B_ψ` are given by their defining property.
- One Lean theorem for each of the two parts.

## Proposition 5.3

Printed text:

> For $\psi, \varphi \in \mathbb C[t]$ we have $[A[\psi], A[\varphi]] = A[\psi\varphi' - \varphi\psi']$. In particular $[A_m, A_l] = (l-m)A_{m+l-1}$ for $m, l \ge 0$ with $m + l \ge 1$.

Status: proved. Lean: `StrongParking.NewFields.bracket`, `StrongParking.NewFields.witt` (file `Remarks/FieldBracketsAndSpectra.lean`).

Formal text:

```lean
variable {n : ℕ}
noncomputable def brk (A B : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ j, (A j * pderiv j (B i) - B j * pderiv j (A i))
variable {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem bracket (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (ψ φ : Polynomial ℂ) {P Q R : Fin n → MvPolynomial (Fin n) ℂ}
    (hP : ∀ s, Pm P s = Apsi last M0 M1 ψ s) (hQ : ∀ s, Pm Q s = Apsi last M0 M1 φ s)
    (hR : ∀ s, Pm R s = Apsi last M0 M1 (ψ * Polynomial.derivative φ - φ * Polynomial.derivative ψ) s) : brk P Q = R
theorem witt (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {m l : ℕ} (hml : 1 ≤ m + l) {P Q R : Fin n → MvPolynomial (Fin n) ℂ}
    (hP : ∀ s, Pm P s = Am last M0 M1 m s) (hQ : ∀ s, Pm Q s = Am last M0 M1 l s) (hR : ∀ s, Pm R s = Am last M0 M1 (m + l - 1) s) (i : Fin n) :
    brk P Q i = C ((l : ℂ) - m) * R i
```

Differences and notes:

- Reader: `bracket` SAME, for the first formula. That the fields A[psi] are polynomial maps is a hypothesis; the paper has it from Lemma 4.6. `witt` SAME, for the second formula, with the same hypothesis.
- `Apsi ψ` is `A[ψ]`, `Am m` is `A_m`, and `brk P Q` is the bracket `[P, Q]`: its coordinate `i` is `P(Q_i) - Q(P_i)`.
- `P`, `Q`, `R` are the polynomial maps with these values.
- Not stated: the sentence after the proposition on the map `ψ ↦ A[ψ]`.

## Lemma 5.4

Printed text:

> Let $\psi \in \mathbb C[t]$, let $G \colon \mathbb C^n \to \mathbb C^n$ be a finite polynomial map, and let $A$ be a polynomial vector field on $\mathbb C^n$ with
>
> $$dG_x\,A(x) = B_\psi(G(x)) \qquad (x \in \mathbb C^n) .$$
>
> For $x \in \mathbb C^n$ let $\mathcal T(x)$ be the set of numbers $t_1, \ldots, t_n$ whose elementary symmetric functions are the coordinates of $G(x)$.
>
> **(1)** $A(x) = 0$ if and only if $\psi(a) = 0$ for every $a \in \mathcal T(x)$.
>
> **(2)** If $\psi(a) = 0$ and $\psi'(a) = 1$ for every $a \in \mathcal T(x)$, then $dA(x)$ is invertible.

Status: proved. Lean: `StrongParking.lemma_zeros_one`, `StrongParking.lemma_zeros_two`.

Formal text:

```lean
variable {n : ℕ}
theorem lemma_zeros_one {ψ : Polynomial ℂ} {G A B : Fin n → MvPolynomial (Fin n) ℂ} (hB : IsBf ψ B) (hG : IsFinMap G) (hA : Lies G A B) {x t : Fin n → ℂ} (ht : esv t = Pm G x) :
    (∀ i, eval x (A i) = 0) ↔ ∀ j, ψ.eval (t j) = 0
```

Formal text:

```lean
variable {n : ℕ}
theorem lemma_zeros_two {ψ : Polynomial ℂ} {G A B : Fin n → MvPolynomial (Fin n) ℂ} (hB : IsBf ψ B) (hG : IsFinMap G) (hA : Lies G A B) {x t : Fin n → ℂ} (ht : esv t = Pm G x)
    (h0 : ∀ j, ψ.eval (t j) = 0) (h1 : ∀ j, (Polynomial.derivative ψ).eval (t j) = 1) : IsUnit (dT A x)
```

Differences and notes:

- One Lean theorem for each of the two parts.
- The numbers `t_1, .., t_n` are given with the hypothesis that their elementary symmetric functions are the coordinates of `G(x)`.
- Second proof: `ShortProofs.S5_3.lemma_zeros_one_short`, `ShortProofs.S5_3.lemma_zeros_two_short` in `ShortProofs/S5_3.lean`, with the same statements. They follow the printed proof, except that Euler polygons with small steps take the place of the flows.

## Lemma 5.5

Printed text:

> Let $z_1, \ldots, z_r$ be variables of positive integral weights $b_1, \ldots, b_r$, and let $Q_1, \ldots, Q_r \in \mathbb C[z_1, \ldots, z_r]$. Let $D_l \ge 1$ be integers such that no monomial of $Q_l$ has a weight greater than $D_l$, and let $Q_l^+$ be the part of $Q_l$ of weight $D_l$. If $0$ is the only common zero of $Q_1^+, \ldots, Q_r^+$, then $Q_1, \ldots, Q_r$ have exactly $\prod_l D_l/\prod_l b_l$ common zeros, counted with multiplicity.

Status: proved. Lean: `StrongParking.lemma_wbezout`.

Formal text:

```lean
variable {n : ℕ}
theorem lemma_wbezout {r : ℕ} {b D : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) (hD : ∀ l, 1 ≤ D l) (Q : Fin r → MvPolynomial (Fin r) ℂ) (hQ : ∀ l, ∀ m ∈ (Q l).support, Finsupp.weight b m ≤ D l)
    (h0 : ∀ z : Fin r → ℂ, (∀ l, eval z (weightedHomogeneousComponent b (D l) (Q l)) = 0) → z = 0) :
    {z : Fin r → ℂ | ∀ l, eval z (Q l) = 0}.Finite ∧ ((∑ᶠ z ∈ {z : Fin r → ℂ | ∀ l, eval z (Q l) = 0}, mlt Q z : ℕ) : ℚ) = (∏ l, (D l : ℚ)) / ∏ i, (b i : ℚ)
```

Differences and notes:

- Reader, statement against the print: SAME. Lean also says that the set of the zeros is finite; the print implies it.
- The points are counted with the dimension of the local ring as the multiplicity.

## Proposition 5.6

Printed text:

> **(1)** Let $\psi \in \mathbb C[t]$. Then $A[\psi](s) = 0$ if and only if every root of $s$ is a zero of $\psi$. In particular, for $m \ge 1$ the only zero of $A_m$ is $0$.
>
> **(2)** Let $k \ge 0$, and let $\psi$ be a polynomial of degree $k+1$ with $k+1$ distinct zeros. Then $A[\psi]$ has exactly $N_k$ zeros, and they are simple.

Status: proved. Lean: `StrongParking.proposition_zeros_one`, `StrongParking.proposition_zeros_two`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem proposition_zeros_one (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) :
    (∀ (ψ : Polynomial ℂ) (s : Fin n → ℂ), Apsi last M0 M1 ψ s = 0 ↔ ∀ t, IsRt W f last s t → ψ.eval t = 0) ∧
    ∀ m, 1 ≤ m → ∀ s, Am last M0 M1 m s = 0 ↔ s = 0
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem proposition_zeros_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} {ψ : Polynomial ℂ} (hd : ψ.natDegree = k + 1) (hz : ψ.roots.toFinset.card = k + 1)
    {P : Fin n → MvPolynomial (Fin n) ℂ} (hP : IsPoly P (Apsi last M0 M1 ψ)) :
    {s | Apsi last M0 M1 ψ s = 0}.Finite ∧ (Set.ncard {s | Apsi last M0 M1 ψ s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) ∧ ∀ s, Apsi last M0 M1 ψ s = 0 → IsUnit (dT P s)
```

Differences and notes:

- Reader, statement against the print: SAME.
- One Lean theorem for each of the two parts.

## Proposition 5.7

Printed text:

> **(1)** $\Theta$ is a system of degree $kh+1$.
>
> **(2)** $\Theta(x) = x$ if and only if all roots of $\pi(x)$ are in $\Sigma$.

Status: proved. Lean: `StrongParking.proposition_map`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem proposition_map (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ, (∀ x, (fun s => eval x (T s)) = Theta f θ last h M0 M1 k x) ∧ IsSys W (k * h + 1) T ∧
      (∀ x, x ∈ FixT T ↔ ∀ t, IsRt W f last (Pm f x) t → t = 0 ∨ t ^ k = 1) ∧ IsRed T
```

Differences and notes:

- Reader, statement against the print: SAME.
- Propositions 5.7 and 5.9 are one Lean theorem. Its last clause is Proposition 5.9.

## Corollary 5.8

Printed text:

> **(1)** Let $k = 1$, let $x \in V$ and let $X = V^{W_x}$. Then $\Theta(x) = x$ if and only if $\pi(x)$ has the root $0$ with multiplicity $\operatorname{codim} X$ and the root $1$ with multiplicity $\dim X$.
>
> **(2)** For $k, l \ge 1$ let $\Theta_k$ and $\Theta_l$ be the systems (5.9) for the parameters $k$ and $l$, with the same basic invariants. Then $V^{\Theta_k} \cap V^{\Theta_l} = V^{\Theta_g}$ for $g = \gcd(k,l)$.

Status: proved. Lean: `StrongParking.NewInterval.one_roots`, `StrongParking.NewInterval.common_zeros` (file `Remarks/IntervalOrdersAndRoots.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem one_roots (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (x : Fin n → ℂ) :
    Theta f θ last h M0 M1 1 x = x ↔ Rm last M0 M1 (Pm f x) = Multiset.replicate (n - finrank ℂ (VW W x)) 0 + Multiset.replicate (finrank ℂ (VW W x)) 1
theorem common_zeros (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {x | Theta f θ last h M0 M1 k x = x} ∩ {x | Theta f θ last h M0 M1 l x = x} = {x | Theta f θ last h M0 M1 (Nat.gcd k l) x = x}
```

Differences and notes:

- Reader: `one_roots` SAME. `common_zeros` SAME.
- `Theta ... k` is the system for the parameter `k`, and `VW W x` is `V^{W_x}`.
- Not stated: the text after the corollary, on the label for the parameter `l` of a point for the parameter `k`, where `k` divides `l`.

## Proposition 5.9

Printed text:

> The system $\Theta$ is reduced.

Status: proved. Lean: `StrongParking.proposition_map`.

Formal text of `proposition_map`: see Proposition 5.7.

Differences and notes:

- Reader, statement against the print: SAME.
- The last clause of the Lean theorem `proposition_map`.

## Example 5.10

Printed text:

> Let $W = S_3$ as in Example 4.7, and let $k = 1$. Then $\Theta = -3E\,U(\pi)\,e_2 = -2f_1\xi_1 - 3f_2\xi_2$, that is,
>
> $$\Theta(z,w) = (z^4 + 3zw^3,\ w^4 + 3z^3w) .$$
>
> Here $\Sigma = \{0,1\}$. By Example 4.10 both roots of $s$ are in $\Sigma$ for exactly $N_1 = 5$ points $s$. For $s = 0$ the roots are $0, 0$. For $s = (0,-1)$ they are $1, 1$. For the three points $s = (s_1, -\frac12)$ with $16s_1^3 = 1$ they are $0, 1$. The fibres of $\pi$ over these points have $1$, $6$ and $3$ points, so $\Theta$ has $1 + 6 + 3 \cdot 3 = 16 = (h+1)^2$ fixed points. Figure 3 shows the three real points $s$ among these five.

Status: proved. Lean: `StrongParking.ExampleS3.example_Theta`. File: `ExampleS3.lean`.

Formal text:

```lean
theorem example_Theta {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    -- the system
    (∀ x : Fin 2 → ℂ, Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = (-3 : ℂ) • (Em (fD 3) (θD 3) M1 x *ᵥ (Um 1 M0 M1 (Pm (fD 3) x) *ᵥ en 1)) ∧
      Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = (-2 * eval x (fD 3 0)) • (fun i => eval x (θD 3 0 i)) - (3 * eval x (fD 3 1)) • fun i => eval x (θD 3 1 i)) ∧
    (∀ z w : ℂ, Theta (fD 3) (θD 3) 1 3 M0 M1 1 ![z, w] = ![z ^ 4 + 3 * z * w ^ 3, w ^ 4 + 3 * z ^ 3 * w]) ∧
    -- the five points `s` and their roots with multiplicity
    {s | ∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1} = {![0, 0], ![0, -1]} ∪ {s | 16 * s 0 ^ 3 = 1 ∧ s 1 = -1 / 2} ∧
    {s | ∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1}.ncard = 5 ∧ (∏ i, (((1 : ℕ) * (3 : ℕ) + (![2, 3] i : ℕ) : ℚ) / (![2, 3] i : ℕ))) = 5 ∧
    Rm 1 M0 M1 ![0, 0] = {0, 0} ∧ Rm 1 M0 M1 ![0, -1] = {1, 1} ∧
    {s : Fin 2 → ℂ | 16 * s 0 ^ 3 = 1 ∧ s 1 = -1 / 2}.ncard = 3 ∧ (∀ s : Fin 2 → ℂ, 16 * s 0 ^ 3 = 1 → s 1 = -1 / 2 → Rm 1 M0 M1 s = {0, 1}) ∧
    -- the fibres and the fixed points
    {x | Pm (fD 3) x = ![0, 0]}.ncard = 1 ∧ {x | Pm (fD 3) x = ![0, -1]}.ncard = 6 ∧
    (∀ s : Fin 2 → ℂ, 16 * s 0 ^ 3 = 1 → s 1 = -1 / 2 → {x | Pm (fD 3) x = s}.ncard = 3) ∧
    (∀ x, Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x ↔ ∀ t, IsRt (Dih 3) (fD 3) 1 (Pm (fD 3) x) t → t = 0 ∨ t = 1) ∧
    {x | Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x}.ncard = 16 ∧ 1 + 6 + 3 * 3 = 16 ∧ 16 = (3 + 1) ^ 2 ∧
    -- the three real points among the five
    {s | (∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) ∧ ∀ i, (s i).im = 0} = {![0, 0], ![0, -1], ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ), -1 / 2]}
```

Differences and notes:

- The hypothesis is that `M0`, `M1` are the matrices of (4.2); they exist by Example 4.7.
- The figure is not a claim. Its three real points are listed: `(0,0)`, `(0,-1)` and `(4^(-2/3), -1/2)`.

## Lemma 6.1

Printed text:

> Let $s \in \mathbb C^n$. There is exactly one continuous function $x_s(R,\varphi)$ on $\{R > R_s\}$ with values in $V$ that lies over $s + te_n$, $t = Re^{i\varphi}$, and satisfies
>
> $$\tag{6.1}
> x_s(R,\varphi) = t^{1/h}(v + o(1)) \qquad (R \to \infty, \text{ uniformly in } \varphi) .$$
>
> It is holomorphic in $t$, and $x_s(R,\varphi+2\pi) = c^{-1}x_s(R,\varphi)$. For $R' \ge R_s$ its restriction to $\{R > R'\}$ is the only such function on $\{R > R'\}$. For $s = 0$, $x_0(R,\varphi) = t^{1/h}v$.

Status: proved. Lean: `StrongParking.lemma_lift`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_lift (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (s : Fin n → ℂ) {R0 : ℝ} (hR0 : ∀ t, IsRt W f last s t → ‖t‖ ≤ R0) :
    ∃ x, IsLiftAt f last h v s R0 x ∧ (∀ w ∈ Out R0, AnalyticAt ℂ x w) ∧ (∀ w ∈ Out R0, x (w + 2 * Real.pi * Complex.I) = mat c⁻¹ *ᵥ x w) ∧
      (∀ R', R0 ≤ R' → ∀ x', IsLiftAt f last h v s R' x' → Set.EqOn x' x (Out R')) ∧ (s = 0 → ∀ w ∈ Out R0, x w = Complex.exp (w / h) • v)
```

Differences and notes:

- Reader, statement against the print: SAME.
- The condition `x_s = t^(1/h) (v + o(1))` is written with a limit for `R → ∞` that is uniform in all angles, as in the print.

## Lemma 6.2

Printed text:

> Let $f$ be a $\rho$-function on $\mathbb C \setminus Z$ that is bounded near every point of $Z$.
>
> **(1)** If $\Gamma f(t) \to 0$ for $t \to \infty$, then $f = 0$.
>
> **(2)** If $\rho(\delta_\infty) = c^{-1}$ and $f(R,\varphi) = o(R^{1/h})$ for $R \to \infty$, uniformly for $0 \le \varphi \le 2\pi$, then $f = 0$.

Status: proved. Lean: `StrongParking.lemma_zero`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem lemma_zero (H : IsUCov Z p) {Γ : Subgroup (GL (Fin n) ℂ)} [Finite Γ] {ρ : deck p →* Γ} {g : Y → Fin n → ℂ} (hg : IsRF ρ {t | t ∉ Z} g) (hb : ∀ z ∈ Z, BddNear Γ p g z) :
    (OrbZero Γ p g → ∀ y, g y = 0) ∧
    ∀ {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ} (_ : Setting W f d θ ds last h)
      {c : W} {v : Fin n → ℂ} (_ : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (_ : Pm f v = en last) {j : ℂ → Y} (_ : IsEnd p j) {δi : deck p} (_ : IsDinf p j δi),
      ((ρ δi : Γ) : GL (Fin n) ℂ) = (c : GL (Fin n) ℂ)⁻¹ →
      (∀ ε : ℝ, 0 < ε → ∃ R1 : ℝ, ∀ w : ℂ, R1 < w.re → 0 ≤ w.im → w.im ≤ 2 * Real.pi → ‖g (j w)‖ ≤ ε * Real.exp (w.re / h)) → ∀ y, g y = 0
```

Differences and notes:

- Reader, statement against the print: SAME.
- The statement is for a finite set `Z` of any size and for any finite group `Γ ⊆ GL(V)`.
- `p : Y → ℂ ∖ Z` is any universal covering, and `j` is the end at infinity.

## Lemma 6.3

Printed text:

> Let $z \in Z$. Then $\ell(\rho_s(\delta_z)) = \operatorname{rk}(1 - \rho_s(\delta_z))$, and this number is the multiplicity of $z$ as a root of $s$. It is $0$ if $z$ is not a root. In particular
>
> $$\tag{6.3}
> \rho_s(\delta_\infty) = c^{-1}, \qquad \sum_{z \in Z} \operatorname{rk}(1 - \rho_s(\delta_z)) = n .$$

Status: proved. Lean: `StrongParking.lemma_type`, `StrongParking.xs_rho`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem lemma_type (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ}
    (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z))
    {s : Fin n → ℂ} (hs : RtsIn W f last Z s) {ρ : deck p →* W} (hρ : IsRho f last h v p j s ρ) :
    (∀ z ∈ Z, rlen (ρ (dz z)) = (1 - mat (ρ (dz z))).rank ∧ (1 - mat (ρ (dz z))).rank = (Rm last M0 M1 s).count z ∧ (¬ IsRt W f last s z → (1 - mat (ρ (dz z))).rank = 0)) ∧
    ρ δi = c⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem xs_rho (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {s : Fin n → ℂ} (hs : RtsIn W f last Z s) :
    ∃ x, IsXs f last h v p j s x ∧ (∀ x', IsXs f last h v p j s x' → x' = x) ∧ (∀ y, HolAt p x y) ∧
      ∃ ρ : deck p →* W, (∀ (δ : deck p) y, x (δ • y) = mat (ρ δ) *ᵥ x y) ∧ (∀ ρ' : deck p →* W, (∀ (δ : deck p) y, x (δ • y) = mat (ρ' δ) *ᵥ x y) → ρ' = ρ) ∧ ∀ δ, IsDinf p j δ → ρ δ = c⁻¹
```

Differences and notes:

- Reader, statement against the print: SAME. `xs_rho` has the existence and the uniqueness of `x_s` and `ρ_s`, which the print has in the text before the lemma.
- Two Lean theorems: the lemma, and the existence and uniqueness of `x_s` and `ρ_s` from the text before it.
- The set `Z` is any finite set.

## Lemma 6.4

Printed text:

> If all roots of $s$ and $s'$ are in $Z$ and $\rho_s = \rho_{s'}$, then $s = s'$.

Status: proved. Lean: `StrongParking.lemma_inj`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem lemma_inj (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {s s' : Fin n → ℂ} (hs : RtsIn W f last Z s) (hs' : RtsIn W f last Z s') {ρ : deck p →* W} (hρ : IsRho f last h v p j s ρ) (hρ' : IsRho f last h v p j s' ρ) : s = s'
```

Differences and notes:

- Reader, statement against the print: SAME.
- The set `Z` is any finite set.

## Lemma 6.5

Printed text:

> **(1)** The group $\Pi_\Sigma$ is free with the basis $\delta_\infty, \nu_1, \ldots, \nu_k$.
>
> **(2)** A positive circle around $0$ with $R < 1$ that starts at $y \in \Delta_0$ lifts to a path from $y$ to $\nu_1\nu_2 \cdots \nu_k\delta_\infty y$. For $1 \le j \le k$ a small positive circle around $e^{2\pi ij/k}$ that starts at a point $y \in \Delta_{j-1}$ with $R < 1$ close to the ray lifts to a path from $y$ to $\nu_j^{-1}y$.
>
> So we can take $\delta_0 = \nu_1 \cdots \nu_k\delta_\infty$, and $\delta_z = \nu_j^{-1}$ for $z = e^{2\pi ij/k}$, $1 \le j \le k$.

Status: proved. Lean: `StrongParking.lemma_sectors`.

Formal text:

```lean
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig k)} {j : ℂ → Y}
theorem lemma_sectors (hk : 1 ≤ k) (H : IsUCov (Sig k) p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) :
    (∀ i, ∃ L, IsDel p j i L) ∧ ∀ L : ℤ → ℂ → Y, (∀ i, IsDel p j i (L i)) →
      (∀ i, ∀ w ∈ Sct k i, L (i + k) (w + 2 * Real.pi * Complex.I) = δi • L i w) ∧
      (∀ i, Set.InjOn (L i) (Sct k i) ∧ IsOpen (L i '' Sct k i)) ∧
      (∀ i, ∃! ν : deck p, IsNu p L i ν) ∧
      ∀ ν : ℤ → deck p, (∀ i, IsNu p L i (ν i)) →
        (∀ i, ν (i + k) = δi * ν i * δi⁻¹) ∧
        (∃ B : FreeGroupBasis (Option (Fin k)) (deck p), B none = δi ∧ ∀ m : Fin k, B (some m) = ν ((m : ℕ) + 1)) ∧
        (∀ w0 ∈ Sct k 0, w0.re < 0 → ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = Complex.exp w0 * Complex.exp (φ * Complex.I)) ∧ l 0 = L 0 w0 ∧
          l (2 * Real.pi) = ((List.ofFn fun i : Fin k => ν (i + 1)).prod * δi) • L 0 w0) ∧
        (∀ i : ℤ, 1 ≤ i → i ≤ k → ∃ r0 : ℝ, 0 < r0 ∧ ∀ w0 ∈ Sct k (i - 1), w0.re < 0 → ‖w0 - sa k i * Complex.I‖ < r0 →
          ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = zr k i + (Complex.exp w0 - zr k i) * Complex.exp (φ * Complex.I)) ∧ l 0 = L (i - 1) w0 ∧ l (2 * Real.pi) = (ν i)⁻¹ • L (i - 1) w0) ∧
        IsLoop p 0 ((List.ofFn fun i : Fin k => ν (i + 1)).prod * δi) ∧ ∀ i : ℤ, 1 ≤ i → i ≤ k → IsLoop p (zr k i) (ν i)⁻¹
```

Differences and notes:

- Reader, statement against the print: SAME. Lean also has some sentences of the text next to the lemma.
- The Lean theorem also states the text before the lemma: the lifts of the sectors exist.
- `p` is any universal covering.

## Lemma 6.6

Printed text:

> Let $\mathrm{lab}(s) = (v_0; v_1, \ldots, v_k)$.
>
> **(1)** $\ell(v_0) = \operatorname{rk}(1-v_0)$ is the multiplicity of the root $0$ of $s$, and $\ell(v_j) = \operatorname{rk}(1-v_j)$ is the multiplicity of the root $e^{2\pi ij/k}$, for $1 \le j \le k$. The multiplicity is $0$ if the number is not a root. In particular $\sum_{i=0}^k \ell(v_i) = n$.
>
> **(2)** For $y \in \mathcal N_0$ and $t(y) \to 0$ the point $x_s(y)$ has a limit $P_s$. This limit lies over $s$, and $W_{P_s} = W_{\operatorname{Fix}(v_0)}$.

Status: proved. Lean: `StrongParking.lemma_limit_cov`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {m : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y}
theorem lemma_limit_cov (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ}
    (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov (Sig (m + 1)) p) (hj : IsEnd p j) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i)) {N : Set Y} (hN : IsN0 p L N)
    {s : Fin n → ℂ} (hs : RtsIn W f last (Sig (m + 1)) s) {x : Y → Fin n → ℂ} (hx : IsXs f last h v p j s x) {ρ : deck p →* W} (hρ : ∀ (δ : deck p) y, x (δ • y) = mat (ρ δ) *ᵥ x y) :
    (∀ i, rlen (labR c m ν ρ i) = (1 - mat (labR c m ν ρ i)).rank ∧ (1 - mat (labR c m ν ρ i)).rank = (Rm last M0 M1 s).count (sgp m i) ∧
      (¬ IsRt W f last s (sgp m i) → rlen (labR c m ν ρ i) = 0)) ∧
    ∑ i, rlen (labR c m ν ρ i) = n ∧
    ∃ P, LimAt0 p N x P ∧ (∀ P', LimAt0 p N x P' → P' = P) ∧ Pm f P = s ∧ ∀ w : W, mat w *ᵥ P = P ↔ ∀ y, mat (labR c m ν ρ 0) *ᵥ y = y → mat w *ᵥ y = y
```

Differences and notes:

- Reader, statement against the print: SAME.
- The label is defined with the universal covering, as in the paper. The limit is written with `ε`.
- The equality of the two groups in the lemma is written for their elements.

## Example 6.7

Printed text:

> Let $W = S_3$ and $k = 1$ as in Example 5.10. Take $c(z,w) = (\zeta^{-1}z, \zeta w)$ and $v = (e^{-\pi i/3}, 0)$. Then (4.6) holds, and $c = s_ls_{l-1}$ for every $l$. The five points $s$ have the following labels.
>
> For $s = 0$ the only root is $0$, so $\mathrm{lab}(s) = (c;1)$, $x_0 = t^{1/3}v$ and $P_0 = 0$.
>
> For $s = (0,-1)$ the only root is $1$, so $\mathrm{lab}(s) = (1;c)$ and $x_s = (t-1)^{1/3}v$. In $\Delta_0$ the argument of $t-1$ tends to $\pi$ for $t \to 0$, so $P_s = e^{\pi i/3}v = (1,0)$.
>
> Let $s = (4^{-2/3}\zeta^l, -\frac12)$ with $l \in \mathbb Z/3$. For $t \in \Delta_0$ take the square roots $\sqrt t$ and $\sqrt{t-1}$ in the upper half plane. Then their sum is in the upper half plane, and with the argument of the sum in $(0,\pi)$
>
> $$x_s = (z,\ 4^{-2/3}\zeta^l/z), \qquad z = e^{-\pi i/3}\Bigl(\frac{\sqrt t + \sqrt{t-1}}2\Bigr)^{2/3} .$$
>
> For $R < 1$ write $\sqrt R = \cos a$ with $0 < a < \frac\pi2$. Then $\sqrt t + \sqrt{t-1}$ tends to $e^{ia}$ for $\varphi \to 0$ and to $e^{i(\pi-a)}$ for $\varphi \to 2\pi$. So $z$ tends to two numbers $z_+$ and $z_-$ with $z_+z_- = 4^{-2/3}$, and $x_s$ tends to $(z_+, \zeta^lz_-)$ and to $(z_-, \zeta^lz_+) = s_l(z_+, \zeta^lz_-)$. By (6.7) the second limit is $v_0^{-1}$ times the first one, so $v_0 = s_l$ and $\mathrm{lab}(s) = (s_l; s_{l-1})$. For $t \to 0$ we get $a \to \frac\pi2$ and $P_s = 4^{-1/3}(1,\zeta^l)$, a point on the mirror of $s_l$.

Status: proved. Lean: `StrongParking.ExampleS3.example_labels`. File: `ExampleS3Rotation.lean`.

Formal text:

```lean
theorem example_labels {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    -- `c` and `v`
    (∀ z w : ℂ, mat (cD 3) *ᵥ ![z, w] = ![(ze 3)⁻¹ * z, ze 3 * w]) ∧ vv = ![Complex.exp (-(Real.pi * Complex.I / 3)), 0] ∧
    mat (cD 3) *ᵥ vv = (ze 3)⁻¹ • vv ∧ Pm (fD 3) vv = en 1 ∧ (∀ l : ℤ, cD 3 = sD 3 l * sD 3 (l - 1)) ∧
    -- `s = 0`
    (∀ t, IsRt (Dih 3) (fD 3) 1 ![0, 0] t ↔ t = 0) ∧
    IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun _ => 1) ![0, 0] (fun w => Complex.exp (w / 3) • vv) ∧
    (∀ L P, LabAt (fD 3) 1 3 (cD 3) vv 0 ![0, 0] L P ↔ L = ![cD 3, 1] ∧ P = 0) ∧
    -- `s = (0, -1)`
    (∀ t, IsRt (Dih 3) (fD 3) 1 ![0, -1] t ↔ t = 1) ∧
    (∃ x : ℂ → Fin 2 → ℂ, IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun _ => cD 3) ![0, -1] x ∧ ∃ lam : ℂ → ℂ,
      (∀ w : ℂ, 0 < w.im → w.im < 2 * Real.pi → Complex.exp (lam w) = Complex.exp w - 1 ∧ 0 < (lam w).im ∧ (lam w).im < 2 * Real.pi ∧ x w = Complex.exp (lam w / 3) • vv) ∧
      Tendsto (fun w => (lam w).im) (le (st 1 0) (st 1 (0 + 1))) (𝓝 Real.pi)) ∧
    Complex.exp (Real.pi * Complex.I / 3) • vv = ![1, 0] ∧
    (∀ L P, LabAt (fD 3) 1 3 (cD 3) vv 0 ![0, -1] L P ↔ L = ![1, cD 3] ∧ P = ![1, 0]) ∧
    -- `s = (4^(-2/3) ζ^l, -1/2)`
    ∀ l : ℤ, (∃ x : ℂ → Fin 2 → ℂ, IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun j => sD 3 (l + 1 - 2 * j)) ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2] x ∧
        (∀ w : ℂ, 0 < w.im → w.im < 2 * Real.pi →
          (∃ p q : ℂ, p ^ 2 = Complex.exp w ∧ 0 < p.im ∧ q ^ 2 = Complex.exp w - 1 ∧ 0 < q.im) ∧
          ∀ p q : ℂ, p ^ 2 = Complex.exp w → 0 < p.im → q ^ 2 = Complex.exp w - 1 → 0 < q.im → p + q = sm w ∧ 0 < (p + q).im ∧
            x w = ![Complex.exp (-(Real.pi * Complex.I / 3)) * ((p + q) / 2) ^ (2 / 3 : ℂ), (((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l / (Complex.exp (-(Real.pi * Complex.I / 3)) * ((p + q) / 2) ^ (2 / 3 : ℂ))]) ∧
        -- the two sides of the cut at the point `R = cos² a`
        ∀ a : ℝ, 0 < a → a < Real.pi / 2 →
          Tendsto sm (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] (Real.log (Real.cos a ^ 2) : ℝ)) (𝓝 (Complex.exp (a * Complex.I))) ∧
          Tendsto sm (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] ((Real.log (Real.cos a ^ 2) : ℝ) + 2 * Real.pi * Complex.I)) (𝓝 (Complex.exp ((Real.pi - a : ℝ) * Complex.I))) ∧
          ∃ zp zm : ℂ, zp * zm = (((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) ∧
            Tendsto x (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] (Real.log (Real.cos a ^ 2) : ℝ)) (𝓝 ![zp, ze 3 ^ l * zm]) ∧
            Tendsto x (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] ((Real.log (Real.cos a ^ 2) : ℝ) + 2 * Real.pi * Complex.I)) (𝓝 ![zm, ze 3 ^ l * zp]) ∧
            ![zm, ze 3 ^ l * zp] = mat (sD 3 l) *ᵥ ![zp, ze 3 ^ l * zm] ∧ ![zm, ze 3 ^ l * zp] = mat (sD 3 l)⁻¹ *ᵥ ![zp, ze 3 ^ l * zm]) ∧
      (∀ L P, LabAt (fD 3) 1 3 (cD 3) vv 0 ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2] L P ↔
        L = ![sD 3 l, sD 3 (l - 1)] ∧ P = (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ l]) ∧
      mat (sD 3 l) *ᵥ ((((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ l]) = (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ l]
```

Differences and notes:

- The hypothesis is that `M0`, `M1` are the matrices of (4.2); they exist by Example 4.7.
- A function on `Δ_0` is a function of `w` with `t = e^w`, and `Δ_0` is the strip `0 < Im w < 2π`. The power `2/3` is the principal power; in the upper half plane this is the power with the argument in `(0, π)`.
- The index `l` is an integer, and not a residue modulo 3. "The only root is 0" is stated as: `t` is a root if and only if `t = 0`.

## Lemma 7.1

Printed text:

> The sheaf $\mathcal E_\beta$ is a holomorphic vector bundle of rank $n$ and degree $\sum_{i=1}^n \beta_i - \sum_{z \in Z} \alpha(\rho(\delta_z))$. If all $\beta_i$ are negative, then $H^0(\mathcal E_\beta) = 0$.

Status: proved. Lean: `StrongParking.lemma_bundle`, `StrongParking.split_deg`.

Formal text:

```lean
variable {n : ℕ} {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem lemma_bundle (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Γ : Subgroup (GL (Fin n) ℂ)} [Finite Γ] (ρ : deck p →* Γ)
    (_h1 : ∀ x : Fin n → ℂ, mat (ρ δi) *ᵥ x = x → x = 0) {Cc : Matrix (Fin n) (Fin n) ℂ} (hCc : IsUnit Cc.det) {β : Fin n → ℝ} (hβ : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k)) :
    IsVB p (IsSec ρ j Cc β) ∧ (∃ N : ℤ, IsDeg p (IsSec ρ j Cc β) N ∧ (N : ℝ) = ∑ k, β k - ∑ z ∈ Z, alph (mat (ρ (dz z)))) ∧
    ((∀ k, β k < 0) → ∀ g : Y → Fin n → ℂ, IsSec ρ j Cc β Set.univ g → ∀ y, g y = 0)
```

Formal text:

```lean
variable {n : ℕ} {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem split_deg (H : IsUCov Z p) {Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop} {N N' : ℤ} (h : IsDeg p Sec N) (h' : IsDeg p Sec N') : N = N'
```

Differences and notes:

- The sheaf is given by its sections on open sets. "A holomorphic bundle on the projective line" is the statement that it is locally free, with a coordinate at infinity.
- `split_deg` says that the degree does not depend on the splitting.
- The set `Z` is any finite set.
- Second proof: `ShortProofs.S7_1.lemma_bundle_short`, `ShortProofs.S7_1.split_deg_short` in `ShortProofs/S7_1.lean`, with the same statements. They follow the printed proof, with two differences: the local bases are glued with the splitting theorem of Birkhoff and Grothendieck, which is proved in `Library/`, and `D` enters through its logarithmic differential.

## Lemma 7.2

Printed text:

> Let $1$ not be an eigenvalue of $\rho(\delta_\infty)$, and let $\sum_{z \in Z} \operatorname{rk}(1-\rho(\delta_z)) = n$. Then
>
> $$\sum_{z \in Z} \alpha(\rho(\delta_z)) = \alpha(\rho(\delta_\infty)) .$$

Status: proved. Lean: `StrongParking.lemma_angles`.

Formal text:

```lean
variable {n : ℕ} {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem lemma_angles (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Γ : Subgroup (GL (Fin n) ℂ)} [Finite Γ] (ρ : deck p →* Γ)
    (h1 : ∀ x : Fin n → ℂ, mat (ρ δi) *ᵥ x = x → x = 0) (h2 : ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n) : ∑ z ∈ Z, alph (mat (ρ (dz z))) = alph (mat (ρ δi))
```

Differences and notes:

- Reader, statement against the print: STRONGER: `Z` can be empty.
- The set `Z` is any finite set, and `Γ` is any finite group.

## Proposition 7.3

Printed text:

> Let $Z \subset \mathbb C$ be finite, $Z \ne \emptyset$. The map $s \mapsto \rho_s$ is a bijection from the set of points $s \in \mathbb C^n$ with all roots in $Z$ onto the set of homomorphisms $\rho \colon \Pi_Z \to W$ with
>
> $$\rho(\delta_\infty) = c^{-1}, \qquad \sum_{z \in Z} \operatorname{rk}(1-\rho(\delta_z)) = n .$$

Status: proved. Lean: `StrongParking.proposition_triv`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem proposition_triv (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) :
    (∀ s, RtsIn W f last Z s → ∃! ρ : deck p →* W, IsRho f last h v p j s ρ) ∧
    ∀ R : (Fin n → ℂ) → (deck p →* W), (∀ s, RtsIn W f last Z s → IsRho f last h v p j s (R s)) →
      Set.BijOn R {s | RtsIn W f last Z s} {ρ | ρ δi = c⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n}
```

Differences and notes:

- Reader, statement against the print: STRONGER: it also has the existence and the uniqueness of each `ρ_s`, and `Z` can be empty.
- The set `Z` is any finite set.

## Corollary 7.4

Printed text:

> Let $\rho$ be as in Proposition 7.3, and let $\beta$ be as in its proof. Then
>
> $$\mathcal E_\beta \cong \mathcal O \oplus \mathcal O(-1)^{\oplus(n-1)} .$$

Status: proved. Lean: `StrongParking.NewSplitting.splitting` (file `Remarks/BundleSplitting.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}
theorem splitting (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {ρ : deck p →* W} (hρ : ρ δi = c⁻¹)
    (hlen : ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n)
    {Cc : MM} (hCc : IsUnit Cc.det) {b : Fin n → ℝ} (hsb : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * b k))
    (hb : ∑ k, b k = alph (mat (ρ δi)) - (n - 1)) {k0 : Fin n} (hb0 : b k0 = 1 / h) (hbn : ∀ k, k ≠ k0 → b k < 0) (hβ : ∃ β : ℂ, (fun i => Cc i k0) = β • v) :
    ∃ (m : Fin n → ℤ) (F : Y → MM), IsSplit p (IsSec ρ j Cc b) m F ∧ ∃ k1, m k1 = 0 ∧ ∀ k, k ≠ k1 → m k = -1
```

Differences and notes:

- Reader: `splitting` SAME. The hypotheses on b have only the numbers beta of the paper as a solution, up to the order of the columns.
- That `Z` is not empty is not written in Lean: it follows, because the ranks add up to `n ≥ 1`.
- `IsSec ρ j Cc b` describes the sections of the bundle `E_β`, and `IsSplit p _ m F` says that `F` is a frame of `E_β` for the numbers `m`: the sections are the `F · a` with `a_k` a section of `O(m_k)`.
- The numbers `b` are those of the proof of Proposition 7.3; here they are described by their sum, their signs and the eigenvalues. The basis is a basis of eigenvectors of `ρ(δ_∞)`.

## Proposition 7.5

Printed text:

> Let $k \ge 1$, let $c$ be as in (4.6), and let $v_0, v_1, \ldots, v_k \in W$ with $v_0v_1 \cdots v_k = c$ and $\sum_{i=0}^k \operatorname{rk}(1-v_i) = n$. Then there is exactly one $s \in \mathbb C^n$ with all roots in $\Sigma$ and $\mathrm{lab}(s) = (v_0; v_1, \ldots, v_k)$. In particular $\ell(v_i) = \operatorname{rk}(1-v_i)$ for every $i$.

Status: proved. Lean: `StrongParking.proposition_surj_cov`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {m : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y}
theorem proposition_surj_cov (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov (Sig (m + 1)) p) (hj : IsEnd p j) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i))
    {V : Fin (m + 2) → W} (h1 : (List.ofFn V).prod = c) (h2 : ∑ i, (1 - mat (V i)).rank = n) :
    (∃! s, RtsIn W f last (Sig (m + 1)) s ∧ ∃ ρ : deck p →* W, IsRho f last h v p j s ρ ∧ labR c m ν ρ = V) ∧ ∀ i, rlen (V i) = (1 - mat (V i)).rank
```

Differences and notes:

- Reader, statement against the print: SAME.
- `IsRho` says that `ρ` is the homomorphism of `s`. It is unique by Proposition 7.3.

## Corollary 7.6

Printed text:

> Let $W$ satisfy (D), and let $c \in W$ have a regular eigenvector whose eigenvalue is a primitive root of unity of order $h$. Then $|\mathrm{Red}(c)| = n!\,h^n/|W|$, and the braid group acts transitively on $\mathrm{Red}(c)$.

Status: proved. Lean: `StrongParking.corollary_factor`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {m : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y}
theorem corollary_factor (S : Setting W f d θ ds last h) {ζ' : ℂ} (hζ : IsPrimitiveRoot ζ' h) {c : W} {v : Fin n → ℂ} (hv : Regular W v) (hcv : mat c *ᵥ v = ζ' • v) :
    (Set.ncard {r : Fin n → W | (∀ i, IsRefl (r i)) ∧ (List.ofFn r).prod = c} : ℚ) = n.factorial * h ^ n / Nat.card W ∧
    ∀ r r' : Fin n → W, (∀ i, IsRefl (r i)) → (List.ofFn r).prod = c → (∀ i, IsRefl (r' i)) → (List.ofFn r').prod = c → Relation.EqvGen Hur (List.ofFn r) (List.ofFn r')
```

Differences and notes:

- The number is an equation of rational numbers.
- The orbits of the braid group are the classes of the equivalence relation that the printed moves generate. The Lean relation uses the printed move itself.
- Second proof: `ShortProofs.S7_5.corollary_factor_short` in `ShortProofs/S7_5.lean`, with the same statement. Step 1 is the printed step. Step 2 counts with the weighted Bézout theorem (the print uses Hilbert series), and Step 3 uses charts of parallel cuts and adjacent braid moves (the print uses the covering over the space of the `n`-element sets).

## Proposition 8.1

Printed text:

> Define $\Psi \colon \mathrm{Park}_c(k) \to V$ by
>
> $$\Psi(uW_{\operatorname{Fix}(v_0)}; v_0, \ldots, v_k) \coloneqq uP_s, \qquad \text{where } \mathrm{lab}(s) = (v_0; v_1, \ldots, v_k) .$$
>
> This is a bijection from $\mathrm{Park}_c(k)$ onto the set $V^\Theta$ of fixed points of $\Theta$. It commutes with $W$, and $\Psi \circ g = \omega_0\Psi$.

Status: proved. Lean: `StrongParking.proposition_Psi_cov`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {m : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y}
theorem proposition_Psi_cov (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ}
    (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov (Sig (m + 1)) p) (hj : IsEnd p j) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i)) {N : Set Y} (hN : IsN0 p L N) :
    ∃ Ψ : Set W × (Fin (m + 2) → W) → (Fin n → ℂ),
      (∀ a ∈ LPark c (m + 1), ∃ s P, LabP f last h c v p j ν N s a.2 P) ∧
      (∀ s P V, LabP f last h c v p j ν N s V P → ∀ u : W, (cosetFix u (V 0), V) ∈ LPark c (m + 1) ∧ Ψ (cosetFix u (V 0), V) = mat u *ᵥ P) ∧
      Set.BijOn Ψ (LPark c (m + 1)) {x | Theta f θ last h M0 M1 (m + 1) x = x} ∧
      (∀ w : W, ∀ a ∈ LPark c (m + 1), Ψ (Ract w a) = mat w *ᵥ Ψ a) ∧
      ∀ a ∈ LPark c (m + 1), Ψ (Rgen c a) = Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h)) • Ψ a
```

Differences and notes:

- Reader, statement against the print: SAME.
- `Rgen c` is the rotation `g`. Its coset part is written `C v_0 ⋯ v_(k-1) c⁻¹`, which is `C b⁻¹` because `v_0 ⋯ v_k = c`.

## Example 8.2

Printed text:

> Let $W = S_3$ and $k = 1$ as in Example 6.7. So $\omega_0 = \zeta$ and $\omega_0 * (a_1,a_2) = (\zeta^2a_1, a_2)$ for $(a_1,a_2) \in \mathbb C^2$. The points $0$ and $(0,-1)$ stay fixed, and the label $(s_l;s_{l-1})$ goes to $(s_{l+2};s_{l+1})$. This is $g$: from $cs_lc^{-1} = s_{l+2}$ we get $b = cs_{l-1}c^{-1} = s_{l+1}$ and $bs_lb^{-1} = s_{l+2}$. On the points, $\omega_0bP_s = \zeta\,s_{l+1}\bigl(4^{-1/3}(1,\zeta^l)\bigr) = 4^{-1/3}(1,\zeta^{l+2}) = P_{\omega_0 * s}$.

Status: proved. Lean: `StrongParking.ExampleS3.example_rotation`. File: `ExampleS3Rotation.lean`.

Formal text:

```lean
theorem example_rotation {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    Complex.exp (2 * Real.pi * Complex.I / ((1 : ℕ) * (3 : ℕ))) = ze 3 ∧
    (∀ a1 a2 : ℂ, wsc ![2, 3] (ze 3) ![a1, a2] = ![ze 3 ^ 2 * a1, a2]) ∧
    wsc ![2, 3] (ze 3) ![0, 0] = ![0, 0] ∧ wsc ![2, 3] (ze 3) ![0, -1] = ![0, -1] ∧
    -- the operation on the five points and on their labels
    (∀ s : Fin 2 → ℂ, (∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) → ∀ L, IsLab (fD 3) 1 3 (cD 3) vv 0 s L →
      IsLab (fD 3) 1 3 (cD 3) vv 0 (wsc ![2, 3] (ze 3) s) (Sieve.rotG (cD 3) (m := 0) L)) ∧
    (∀ l : ℤ, wsc ![2, 3] (ze 3) ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2] = ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ (l + 2), -1 / 2] ∧
      (∀ L, IsLab (fD 3) 1 3 (cD 3) vv 0 ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2] L ↔ L = ![sD 3 l, sD 3 (l - 1)]) ∧
      (∀ L, IsLab (fD 3) 1 3 (cD 3) vv 0 (wsc ![2, 3] (ze 3) ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2]) L ↔ L = ![sD 3 (l + 2), sD 3 (l + 1)]) ∧
      Sieve.rotG (cD 3) (m := 0) ![sD 3 l, sD 3 (l - 1)] = ![sD 3 (l + 2), sD 3 (l + 1)] ∧
      cD 3 * sD 3 l * (cD 3)⁻¹ = sD 3 (l + 2) ∧ cD 3 * sD 3 (l - 1) * (cD 3)⁻¹ = sD 3 (l + 1) ∧ sD 3 (l + 1) * sD 3 l * (sD 3 (l + 1))⁻¹ = sD 3 (l + 2) ∧
      -- the points
      ze 3 • (mat (sD 3 (l + 1)) *ᵥ ((((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ l])) = (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ (l + 2)] ∧
      (∀ L P, LabAt (fD 3) 1 3 (cD 3) vv 0 (wsc ![2, 3] (ze 3) ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2]) L P → P = (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ (l + 2)]))
```

Differences and notes:

- The hypothesis is that `M0`, `M1` are the matrices of (4.2); they exist by Example 4.7.
- `g` is `Sieve.rotG`, the rotation of the pairs `(v_0; v_1)`. The index `l` is an integer, and not a residue modulo 3.

## Lemma 8.3

Printed text:

> Let $G$ be a finite group, and let $A$ and $B$ be finite $G$-sets with $|A^L| = |B^L|$ for every subgroup $L$ of $G$. Then $A$ and $B$ are isomorphic.

Status: proved. Lean: `StrongParking.lemma_burnside`.

Formal text:

```lean
theorem lemma_burnside {G A B : Type*} [Group G] [Finite G] [MulAction G A] [MulAction G B] [Finite A] [Finite B]
    (h : ∀ L : Subgroup G, Nat.card {a : A // ∀ g ∈ L, g • a = a} = Nat.card {b : B // ∀ g ∈ L, g • b = b}) :
    ∃ F : A ≃ B, ∀ (g : G) (a : A), F (g • a) = g • F a
```

Differences and notes:

- Reader, statement against the print: SAME.
- An isomorphism of `G`-sets is a bijection `F` with `F(g a) = g F(a)`.

## Lemma 8.4

Printed text:

> Let $T$ be a reduced system of degree $kh+1$, and let $\omega$ be a root of unity with $\omega^{kh} = 1$. Let $C_{kh}$ act on $V$ through multiplication by $\omega$. Then $T$ commutes with $W \times C_{kh}$, and for every subgroup $L$ of $W \times C_{kh}$ exactly $(kh+1)^{\dim V^L}$ elements of $V^T$ are fixed by $L$.

Status: proved. Lean: `StrongParking.lemma_bezout`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_bezout {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSys W (k * h + 1) T) (hr : IsRed T) {ω : ℂ} (hω : ω ^ (k * h) = 1) :
    (∀ x, cyc (N := k * h) (W := W) ω 1 x = x) ∧ (∀ (g g' : W × Multiplicative (ZMod (k * h))) x, cyc ω (g * g') x = cyc ω g (cyc ω g' x)) ∧
    (∀ (g : W × Multiplicative (ZMod (k * h))) x, (fun s => eval (cyc ω g x) (T s)) = cyc ω g fun s => eval x (T s)) ∧
    ∀ L : Subgroup (W × Multiplicative (ZMod (k * h))), Set.ncard {x | x ∈ FixT T ∧ ∀ g ∈ L, cyc ω g x = x} = (k * h + 1) ^ finrank ℂ (VL ω L)
```

Differences and notes:

- Reader, statement against the print: STRONGER: `W` is any subgroup of `GL_n(ℂ)`.
- The cyclic group acts by powers of `ω`. Lean also says that this is an action and that `T` commutes with it.

## Remark 8.5

Printed text:

> Let $\omega$, $c$, $\varsigma$, $W'$ and $c'$ be as in Step 2 of the proof. Then $\varsigma$ is an isomorphism $W' \to W$ that maps $c'$ to $c$ and preserves the lengths. So it is a bijection from the tuples $(v_0, \ldots, v_k)$ of $c'$ to those of $c$. It commutes with $g$ and with every other map that is defined by the products in the group. Therefore for a statement on these tuples that contains only $k$, the degrees and such maps, it is enough to treat $\omega_0$ and an element $c$ as in (4.6).

Status: proved. Lean: `StrongParking.Remark85.remark_8_5`, `StrongParking.Remark85.rotG_iso`, `StrongParking.Remark85.enough` (file `Remarks/S8_5.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem remark_8_5 (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : HasReg W (ω ^ (m + 1))⁻¹ c) :
    (∃ τ : ℂ ≃+* ℂ, τ ω = om (m + 1) h) ∧
    ∀ τ : ℂ ≃+* ℂ, τ ω = om (m + 1) h → ∃ (W' : Subgroup (GL (Fin n) ℂ)) (e : W ≃* W'),
      (∀ w : W, mat (e w) = (mat w).map τ) ∧ IsCRG W' ∧ IsDuality W' h ∧ (∀ d, IsDegrees W d → IsDegrees W' d) ∧ (∀ ds, IsCodegrees W ds → IsCodegrees W' ds) ∧
      HasReg W' (om (m + 1) h ^ (m + 1))⁻¹ (e c) ∧ om (m + 1) h ^ (m + 1) = Complex.exp (2 * Real.pi * Complex.I / h) ∧ (∀ w : W, rlen (e w) = rlen w) ∧
      ∀ k : ℕ, Set.BijOn (fun (v : Fin (k + 1) → W) i => e (v i)) (NC c k) (NC (e c) k) ∧
        (∀ v : Fin (k + 1) → W, (fun i => e (rotH c v i)) = rotH (e c) fun i => e (v i)) ∧
        ∀ (a : Rule k) (v : Fin (k + 1) → W), (fun i => e (ruleMap c a v i)) = ruleMap (e c) a fun i => e (v i)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem rotG_iso {n' : ℕ} {W' : Subgroup (GL (Fin n') ℂ)} (e : W ≃* W') (c : W) {m : ℕ} (v : Fin (m + 2) → W) : (fun i => e (rotG c v i)) = rotG (e c) fun i => e (v i)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem enough (h m : ℕ) (P : (Fin n → ℕ) → (X : Type) → Set X → (Rule (m + 1) → X → X) → Prop)
    (hP : ∀ (d : Fin n → ℕ) (X X' : Type) (S : Set X) (S' : Set X') (op : Rule (m + 1) → X → X) (op' : Rule (m + 1) → X' → X') (F : X ≃ X'),
      F '' S = S' → (∀ a x, F (op a x) = op' a (F x)) → P d X' S' op' → P d X S op)
    (h0 : ∀ (W' : Subgroup (GL (Fin n) ℂ)), IsCRG W' → IsDuality W' h → ∀ d, IsDegrees W' d → ∀ c' : W', HasReg W' (om (m + 1) h ^ (m + 1))⁻¹ c' →
      P d (Fin (m + 2) → W') (NC c' (m + 1)) (ruleMap c'))
    (hW : IsCRG W) (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : HasReg W (ω ^ (m + 1))⁻¹ c) :
    P d (Fin (m + 2) → W) (NC c (m + 1)) (ruleMap c)
```

Differences and notes:

- Reader: `remark_8_5` STRONGER (each field automorphism that sends `ω` to `ω_0`; also irreducibility, (D), the degrees and the codegrees); `rotG_iso` and `enough` SAME, each for its clause. The three together cover the remark.
- The group `W'` and the isomorphism are made in the statement. `e` is the inverse of the printed `ς`.
- "Every other map that is defined by the products in the group" is `ruleMap c a`: each place of the image is a word in `c, v_0, .., v_k` and their inverses (`Rule`). `rotG` is `g`, and `rotH` is the rotation of the tuples.
- The last sentence of the remark is `enough`: `P` is any property of the degrees, the set of the tuples and such maps that does not change under a bijection. The case `ω_0` is its hypothesis `h0`.

## Lemma 8.6

Printed text:

> Let $T$ be a system, let $v \in V^T$, and let $a$ be the dimension of $\ker(dT(v)-\mathrm{id})$. Then $\operatorname{mult}(v) \ge 2^a$.

Status: proved. Lean: `StrongParking.GapMultiplicity.kernel_system` (file `Remarks/HyperplanePointCount.lean`).

Formal text:

```lean
variable {n : ℕ}
theorem kernel_system {D : ℕ} (hD : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) {v : Fin n → ℂ} (hv : v ∈ ComplexParking.VT T) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) ∧
      2 ^ finrank ℂ (LinearMap.ker (Matrix.of (fun i j => eval v (pderiv j (T i))) - 1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) ≤ PARKDEGEN.mult T v
```

Differences and notes:

- Reader: STRONGER. It needs no group: `T` is given by `n` forms of a degree `D ≥ 2` with the only common zero 0. A system is the case `D = kh + 1`.
- The theorem also says that `C[V]/(T - id)` has finite dimension. The paper has this in the proof, from the theorem of Bézout. The multiplicity `mult T v` is the dimension of the local ring at `v`.
- `StrongParking.NewMultiplicity.kernel_bound` (file `Remarks/MultiplicityBound.lean`) is the bound for each polynomial map with a quotient of finite dimension. Its proof is not the printed one: it uses weights on the polynomials, and no elimination of variables.

## Theorem 8.7

Printed text:

> Let $W$ satisfy (D), and let $k \ge 1$. The reduced systems form a non-empty Zariski open subset of $\mathcal A$.

Status: proved. Lean: `StrongParking.theorem_generic`.

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem theorem_generic (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h)
    (m : ℕ) : GSTRONG.ZOpen (RedSys W ((m + 1) * h + 1)) ∧ (RedSys W ((m + 1) * h + 1)).Nonempty
```

Differences and notes:

- Reader, statement against the print: SAME.
- `ZOpen` is Zariski open in the vector space of the equivariant homogeneous maps.

## Theorem 8.8

Printed text:

> Let $W$, $k$, $\omega$ and $c$ be as in Theorem 3.1. For every system $T$ of degree $kh+1$ there is a surjective map $\Phi \colon \mathrm{Park}_c(k) \to V^T$ that commutes with $W$ and carries $g$ to multiplication by $\omega$, such that $|\Phi^{-1}(v)| = \operatorname{mult}(v)$ for every $v \in V^T$.

Status: proved. Lean: `StrongParking.theorem_every`.

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem theorem_every (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h)
    (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) :
    ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
      (∀ w : W, ∀ a ∈ LPark c (m + 1), Φ (Ract w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ LPark c (m + 1), Φ (Rgen c a) = ω • Φ a) ∧
      ∀ v ∈ VT T, {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.ncard = mult T v
```

Differences and notes:

- `mult T v` is the dimension of the local ring at `v` of the equations `T(x) = x`.
- Second proof: `ShortProofs.S8_7.theorem_every_short` in `ShortProofs/S8_7.lean`, with the same statement. It follows the printed proof, except that the conservation of the local multiplicity is proved and not cited.

## Text of the proof of Theorem 8.8: the maps that the proof constructs

Printed text (parts of the proof):

> Choose a reduced $T_1$ and put $T_t = (1-t)T + tT_1$. By Theorem 8.7 such $T_1$ exist [...] $(0,a]$ for some $a > 0$. [...] On an overlap the local branches therefore match in exactly one way. We start at $a$ and continue them along each compact subinterval $[b,a]$, $b > 0$. This gives continuous branches $v_1, \ldots, v_N$ on $(0,a]$. [...] each branch [...] converges to its centre [...]. Consequently
>
> $$\Phi_a \colon V^{T_a} \to V^T, \qquad \Phi_a(v_j(a)) = \lim_{t \downarrow 0} v_j(t)$$
>
> is $G$-equivariant with fibre sizes $\operatorname{mult}(v) \ge 1$. Set $\Phi = \Phi_a \circ f^{-1}$ for any $G$-isomorphism $f \colon V^{T_a} \to \mathrm{Park}_c(k)$ from Theorem 3.1 (2).

Status: proved, for the sentences above. Lean: `StrongParking.ConstructedMaps.branch_unique`, `StrongParking.ConstructedMaps.branch_limit`, `StrongParking.ConstructedMaps.construct`, `StrongParking.ConstructedMaps.proof_map_exists`, `StrongParking.ConstructedMaps.constructed_deform`, `StrongParking.ConstructedMaps.constructed_props` (file `Remarks/ConstructedMaps.lean`), with `StrongParking.theorem_generic` (Theorem 8.7).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {D : ℕ}
noncomputable def line (T T₁ : Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) : Fin n → MvPolynomial (Fin n) ℂ := (1 - (t : ℂ)) • T + (t : ℂ) • T₁
noncomputable def seg (T T₁ : EqMaps W D) (t : ℝ) : EqMaps W D := T + (t : ℂ) • (T₁ - T)
structure IsConstructed (c : W) (m h : ℕ) (ω : ℂ) (T T₁ : Fin n → MvPolynomial (Fin n) ℂ) (a : ℝ) (b : (Fin n → ℂ) → ℝ → Fin n → ℂ)
    (f : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop where
  red_one : IsGoodMap W ((m + 1) * h + 1) T₁
  pos : 0 < a
  red : ∀ t ∈ Set.Ioc 0 a, IsGoodMap W ((m + 1) * h + 1) (line T T₁ t)
  cont : ∀ x ∈ VT (line T T₁ a), ContinuousOn (b x) (Set.Ioc 0 a)
  bij : ∀ t ∈ Set.Ioc 0 a, Set.BijOn (fun x => b x t) (VT (line T T₁ a)) (VT (line T T₁ t))
  start : ∀ x ∈ VT (line T T₁ a), b x a = x
  iso : Set.BijOn f (VT (line T T₁ a)) (LPark c (m + 1))
  iso_W : ∀ (w : W), ∀ x ∈ VT (line T T₁ a), f (mat w *ᵥ x) = Ract w (f x)
  iso_g : ∀ x ∈ VT (line T T₁ a), f (ω • x) = Rgen c (f x)
  lim : ∀ x ∈ VT (line T T₁ a), Filter.Tendsto (b x) (𝓝[>] 0) (𝓝 (Φ (f x)))
def IsProofMap (c : W) (m h : ℕ) (ω : ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop :=
  ∃ T₁ a b f, IsConstructed c m h ω T T₁ a b f Φ
theorem branch_unique (hD : 2 ≤ D) {T T₁ : EqMaps W D} {a : ℝ} (hred : ∀ t ∈ Set.Ioc 0 a, seg T T₁ t ∈ RedSys W D) {γ γ' : ℝ → Fin n → ℂ}
    (h1 : ContinuousOn γ (Set.Ioc 0 a)) (h2 : ContinuousOn γ' (Set.Ioc 0 a)) (h3 : ∀ t ∈ Set.Ioc 0 a, γ t ∈ VT (seg T T₁ t).1)
    (h4 : ∀ t ∈ Set.Ioc 0 a, γ' t ∈ VT (seg T T₁ t).1) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 a) (h0 : γ t₀ = γ' t₀) : ∀ t ∈ Set.Ioc 0 a, γ t = γ' t
theorem branch_limit (hD : 2 ≤ D) {T T₁ : EqMaps W D} (hT : IsSystem W D T.1) {a : ℝ} (ha : 0 < a) {γ : ℝ → Fin n → ℂ}
    (h1 : ContinuousOn γ (Set.Ioc 0 a)) (h3 : ∀ t ∈ Set.Ioc 0 a, γ t ∈ VT (seg T T₁ t).1) : ∃ z ∈ VT T.1, Filter.Tendsto γ (𝓝[>] 0) (𝓝 z)
variable {h m : ℕ} {ω : ℂ} {c : W} {T T₁ : Fin n → MvPolynomial (Fin n) ℂ} {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ}
theorem construct (hh : 1 ≤ h) (hT : IsSystem W ((m + 1) * h + 1) T) (hT₁ : IsGoodMap W ((m + 1) * h + 1) T₁) {a : ℝ} (ha : 0 < a)
    (hred : ∀ t ∈ Set.Ioc 0 a, IsGoodMap W ((m + 1) * h + 1) (line T T₁ t)) {f : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)}
    (hf : Set.BijOn f (VT (line T T₁ a)) (LPark c (m + 1))) (hfW : ∀ (w : W), ∀ x ∈ VT (line T T₁ a), f (mat w *ᵥ x) = Ract w (f x))
    (hfg : ∀ x ∈ VT (line T T₁ a), f (ω • x) = Rgen c (f x)) : ∃ b Φ, IsConstructed c m h ω T T₁ a b f Φ
theorem proof_map_exists (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (hT₁ : IsGoodMap W ((m + 1) * h + 1) T₁) : ∃ a b f Φ, IsConstructed c m h ω T T₁ a b f Φ
theorem constructed_deform (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) {a : ℝ} {b : (Fin n → ℂ) → ℝ → Fin n → ℂ} {f : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)}
    (H : IsConstructed c m h ω T T₁ a b f Φ) : PLF1.IsDeformMap c m ω T T₁ Φ
theorem constructed_props (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (H : IsProofMap c m h ω T Φ) :
    Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
      (∀ w : W, ∀ p ∈ LPark c (m + 1), Φ (Ract w p) = mat w *ᵥ Φ p) ∧ (∀ p ∈ LPark c (m + 1), Φ (Rgen c p) = ω • Φ p) ∧
      ∀ v ∈ VT T, {p | p ∈ LPark c (m + 1) ∧ Φ p = v}.ncard = mult T v
```

Differences and notes:

- `IsConstructed` is "a map constructed in the proof", with all the choices: `T₁`, `a`, the branches `b` and the isomorphism `f`. It does not contain that the branches or `Φ` commute with the group, or the numbers of the fibres; these are conclusions. The branches have their end points `x ∈ V^(T_a)` as indices, in the place of `1, .., N`.
- Reader: `branch_unique` SAME and `branch_limit` SAME, each for its clause. `construct` WEAKER: that `Φ` commutes with the group and that the fibres have `mult(v)` elements are not in it; `constructed_props` has them, for each map that `construct` gives. `proof_map_exists` WEAKER: the reduced system `T₁` is a hypothesis; `theorem_generic` gives one. `constructed_props` WEAKER: the map is a hypothesis; `proof_map_exists` gives one. The three theorems and Theorem 8.7 together have the printed sentences.
- `constructed_deform` has no printed sentence of its own. It says that each constructed map is a limit map (`IsDeformMap`), so each theorem of this folder with the hypothesis `IsDeformMap` holds for the constructed maps.
- Not stated: that the reduced parameters are a Zariski open subset of `ℂ` (the file has only the interval `(0,a]`), and that each ball around a point `v` of `V^T` contains exactly `mult(v)` simple fixed points. The Lean proof does not use the balls. The number `N = (kh+1)^n` of the branches is the number of the fixed points of the reduced system `T_a` (Theorem 3.1).

## Corollary 8.9

Printed text:

> Let $T$ be a system of degree $kh+1$, and let $\Phi$ be a map constructed in the proof of Theorem 8.8. Let $v \in V^T$, and let $G_v$ be the stabilizer of $v$ in $W \times C_{kh}$. Then for every subgroup $H$ of $G_v$ exactly $\operatorname{mult}_{V^H}(v)$ elements of $\Phi^{-1}(v)$ are fixed by $H$. So, up to isomorphism, the $G_v$-set $\Phi^{-1}(v)$ does not depend on $T_1$, on $a$ or on the isomorphism $V^{T_a} \to \mathrm{Park}_c(k)$.

Status: proved. Lean: `StrongParking.collision_printed`, with `StrongParking.ConstructedMaps.constructed_deform` and `StrongParking.ConstructedMaps.constructed_marks` (file `Remarks/ConstructedMaps.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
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
        ∀ g : W × ℕ, pmat ω g *ᵥ v = v → ∀ a, a ∈ LPark c (m + 1) → Φ₁ a = v → e (pact c m g a) = pact c m g (e a))
```

Differences and notes:

- `IsDeformMap c m ω T T' Φ` says that `Φ` is a map as in the proof of Theorem 8.8, for the reduced system `T'`. The Lean theorem also says that `T'` and `Φ` exist, and it repeats the properties of `Φ` from Theorem 8.8.
- A subgroup `H` of the stabilizer is given by any set `S` of pairs `(w, j)` that fix `v`; the pair acts as `ω^j w`. The number of the elements that `S` fixes is the number for the subgroup that `S` generates.
- `mult_(V^H)(v)` is written in linear coordinates of `V^H` (`IsCoord`), and the equation holds for all choices of the coordinates.
- The last sentence is the last clause: for two maps `Φ₁` and `Φ₂` there is a bijection of the fibres over `v` that commutes with the stabilizer of `v`.
- The maps constructed in the proof have the property `IsDeformMap`: this is `constructed_deform`, in the entry before this one. `constructed_marks` is the first statement of the corollary with the constructed maps in the hypothesis:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {h m : ℕ} {ω : ℂ} {c : W} {T T₁ : Fin n → MvPolynomial (Fin n) ℂ} {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ}
theorem constructed_marks (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (H : IsProofMap c m h ω T Φ) {v : Fin n → ℂ} (hv : v ∈ VT T) (S : Set (W × ℕ)) (hS : ∀ g ∈ S, PLF1.pmat ω g *ᵥ v = v)
    {r : ℕ} {B : Matrix (Fin n) (Fin r) ℂ} {A : Matrix (Fin r) (Fin n) ℂ} (hBA : PLF1.IsCoord (PLF1.FixS S ω) B A) :
    {p | p ∈ LPark c (m + 1) ∧ Φ p = v ∧ ∀ g ∈ S, PLF1.pact c m g p = p}.ncard = mult (PLF1.resT B A T) (A *ᵥ v)
```

- Reader: `constructed_marks` WEAKER, because the last sentence of the corollary is not in it. The last clause of `collision_printed` has this sentence, and by `constructed_deform` it holds for two constructed maps.
- The introduction prints this corollary as Theorem 1.7.
- The end of Section 2 uses the corollary for the stabilizer `H` of a fixed point on a line. This case has no theorem of its own here.


## Remark 8.10

Printed text:

> Let $T$ be a system and let $y \ne 0$ be a fixed point of $T$. For $0 \le t \le 1$ put
>
> $$T_t := e^{2\pi it}\,T, \qquad y_t := e^{-2\pi it/(kh)}\,y .$$
>
> As $T$ is homogeneous of degree $kh+1$, $y_t$ is a fixed point of $T_t$. The path $T_t$ begins and ends at $T$. The path $y_t$ begins at $y$ and ends at $e^{-2\pi i/(kh)}y$, and this is another fixed point of $T$, because $kh \ge 2$. So a fixed point that we follow along a loop of systems need not return to its starting point. One of the open questions at the end of the paper asks which permutations of the fixed points arise from loops of reduced systems.

Status: proved. Lean: `StrongParking.GapLoopAll.loop_all` (file `Remarks/LoopOfSystems.lean`), `StrongParking.NewRemarks.loop` (file `Remarks/LoopGradientMilnor.lean`).

Formal text (`Remarks/LoopOfSystems.lean`):

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {N : ℕ}
theorem loop_all (hN : 2 ≤ N) (T : EqMaps W (N + 1)) (hT : IsSystem W (N + 1) T.1) {y : Fin n → ℂ} (hy : y ∈ VT T.1) (hy0 : y ≠ 0) :
    ∃ (l : unitInterval → EqMaps W (N + 1)) (z : unitInterval → Fin n → ℂ), Continuous l ∧ Continuous z ∧
      (∀ t, l t = Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) • T) ∧ (∀ t, z t = Complex.exp (-(2 * Real.pi * Complex.I * (t : ℝ) / N)) • y) ∧
      (∀ t, IsSystem W (N + 1) (l t).1 ∧ z t ∈ VT (l t).1) ∧ l 0 = T ∧ l 1 = T ∧ z 0 = y ∧
      z 1 = Complex.exp (-(2 * Real.pi * Complex.I / N)) • y ∧ z 1 ∈ VT T.1 ∧ z 1 ≠ y
```

Formal text (`Remarks/LoopGradientMilnor.lean`):

```lean
variable {n : ℕ}
theorem loop {N : ℕ} (hN : 2 ≤ N) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous (N + 1)) {y : Fin n → ℂ} (hy : ∀ i, eval y (T i) = y i) (y0 : y ≠ 0) :
    (∀ (t : ℝ) (i : Fin n), Complex.exp (2 * Real.pi * Complex.I * t) * eval (Complex.exp (-(2 * Real.pi * Complex.I * t / N)) • y) (T i) = (Complex.exp (-(2 * Real.pi * Complex.I * t / N)) • y) i) ∧
    Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ)) = 1 ∧ Complex.exp (2 * Real.pi * Complex.I * (1 : ℝ)) = 1 ∧
    Complex.exp (-(2 * Real.pi * Complex.I * (0 : ℝ) / N)) • y = y ∧
    Complex.exp (-(2 * Real.pi * Complex.I * (1 : ℝ) / N)) • y = (Complex.exp (2 * Real.pi * Complex.I / N))⁻¹ • y ∧
    (Complex.exp (2 * Real.pi * Complex.I / N))⁻¹ • y ≠ y
```

Differences and notes:

- Reader: `loop_all` STRONGER: it has every statement of the remark, for each subgroup `W` of `GL_n(C)` and each `N ≥ 2`. It also says that each `T_t` is a system and that the two paths are continuous. `EqMaps W (N+1)` is the space of the equivariant maps of degree `N+1`, with the topology of the coefficients.
- Reader: `loop` STRONGER: for every homogeneous T of a degree N+1 with N >= 2 and for all real t. The continuity is in `loop_all` only.
- `N` is `kh`, and `N ≥ 2`. The theorem `loop` needs only the degree of `T`.
- That `T_t` has the coordinates `e^{2πit} T_i` is written in the first clause; `T_0 = T_1 = T` are the clauses on the factor.
- `StrongParking.GapLoop.loop_action` (file `Remarks/NoContinuousChoice.lean`) has the closed path and its lifts in the space of the pairs, for reduced systems only. The paper does not print this.

## Lemma 9.1

Printed text:

> For $x \in V$, $\ker E(x) = \ker U(\pi(x))$.

Status: proved. Lean: `StrongParking.lemma_kernel`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_kernel (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) (x : Fin n → ℂ) :
    LinearMap.ker (Em f θ M1 x).mulVecLin = LinearMap.ker (Um last M0 M1 (Pm f x)).mulVecLin
```

Differences and notes:

- Reader, statement against the print: SAME.
- `Setting` holds the standing data of Section 4: basic invariants, basic fields, the degrees in increasing order, and the condition (D). `M0` and `M1` are the matrices of (4.2).

## Theorem 9.2

Printed text:

> Let $W$ satisfy (D) and let $k \ge 1$.
>
> **(1)** The map $X \mapsto T_X$ is a linear bijection from $\mathcal X_k$ onto the space of $W$-equivariant maps $V \to V$ whose coordinates are $0$ or homogeneous polynomials of degree $kh+1$. For $x \in V$, $T_X(x) = x$ if and only if $G_X(\pi(x)) = 0$. So $\pi$ induces a bijection from the set of $W$-orbits in $V^{T_X}$ onto the set of zeros of $G_X$.
>
> **(2)** $T_X$ is a system if and only if $0$ is the only zero of the field $s \mapsto U(s)X(s)$. Let this hold. Then $G_X$ has $N_k$ zeros, counted with multiplicity. Also $T_X$ is reduced if and only if all zeros of $G_X$ are simple, that is, if and only if $G_X$ has $N_k$ distinct zeros.
>
> **(3)** For $X(s) = (-1)^kU(s)^ke_n$, $T_X$ is the system $\Theta$ of (5.9), and all zeros of $G_X$ are simple. They are the $N_k$ points $s \in \mathbb C^n$ with all roots in $\Sigma$.

Status: proved. Lean: `StrongParking.theorem_orbit_one`, `StrongParking.theorem_orbit_two`, `StrongParking.theorem_orbit_three`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem theorem_orbit_one (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Φ : XX d h k →ₗ[ℂ] EqS W (k * h + 1), Function.Bijective Φ ∧ (∀ X x, Pm (Φ X).1 x = TX f θ h M1 X.1 x) ∧
      ∀ X : XX d h k, (∀ x, x ∈ FixT (Φ X).1 ↔ GX last M0 M1 X.1 (Pm f x) = 0) ∧ Set.SurjOn (Pm f) (FixT (Φ X).1) {s | GX last M0 M1 X.1 s = 0} ∧
        ∀ x ∈ FixT (Φ X).1, ∀ x' ∈ FixT (Φ X).1, Pm f x = Pm f x' ↔ ∃ w : W, mat w *ᵥ x = x'
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem theorem_orbit_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) {X T G : Fin n → MvPolynomial (Fin n) ℂ} (hX : X ∈ XX d h k)
    (hT : ∀ x, Pm T x = TX f θ h M1 X x) (hG : IsPoly G (GX last M0 M1 X)) :
    (IsSys W (k * h + 1) T ↔ ∀ s, Um last M0 M1 s *ᵥ Pm X s = 0 ↔ s = 0) ∧
    (IsSys W (k * h + 1) T → {s | Pm G s = 0}.Finite ∧ ((∑ᶠ s ∈ {s | Pm G s = 0}, mlt G s : ℕ) : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) ∧
      (IsRed T ↔ ∀ s, Pm G s = 0 → mlt G s = 1) ∧ (IsRed T ↔ (Set.ncard {s | Pm G s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i)))
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem theorem_orbit_three (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) {X G : Fin n → MvPolynomial (Fin n) ℂ}
    (hX : ∀ s, Pm X s = (-1 : ℂ) ^ k • (Um last M0 M1 s ^ k *ᵥ en last)) (hG : IsPoly G (GX last M0 M1 X)) :
    X ∈ XX d h k ∧ (∀ x, TX f θ h M1 X x = Theta f θ last h M0 M1 k x) ∧ (∀ s, Pm G s = 0 → IsUnit (dT G s)) ∧
      (∀ s, Pm G s = 0 ↔ ∀ t, IsRt W f last s t → t = 0 ∨ t ^ k = 1) ∧ {s | Pm G s = 0}.Finite ∧ (Set.ncard {s | Pm G s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i)
```

Differences and notes:

- One Lean theorem for each of the three parts.
- `Setting` holds the standing data of Section 4: basic invariants, basic fields, the degrees in increasing order, and the condition (D). `M0` and `M1` are the matrices of (4.2).
- Second proof: `ShortProofs.S9_2.theorem_orbit_one_short`, `ShortProofs.S9_2.theorem_orbit_two_short`, `ShortProofs.S9_2.theorem_orbit_three_short` in `ShortProofs/S9_2.lean`, with the same statements. They follow the printed proof.

## Proposition 9.3

Printed text:

> For $p \in \mathbb C[s_1, \ldots, s_n]$ the polynomial $p(f_1, \ldots, f_n)$ is in $I_X$ if and only if $p \in J_X$. The map $p \mapsto p(f_1, \ldots, f_n)$ induces an isomorphism
>
> $$\mathbb C[s_1, \ldots, s_n]/J_X \longrightarrow \bigl(\mathbb C[V]/I_X\bigr)^W .$$

Status: proved. Lean: `StrongParking.NewQuotient.one_forms`, `StrongParking.NewQuotient.quotient` (file `Remarks/FixedPointQuotient.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem one_forms (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {α : Fin n → MvPolynomial (Fin n) ℂ} (hα : ∀ (w : W) x, Pm α (mat w *ᵥ x) ᵥ* mat w = Pm α x) :
    ∃ c : Fin n → MvPolynomial (Fin n) ℂ, ∀ x, Pm α x = Pm c (Pm f x) ᵥ* Jac f x
theorem quotient (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {X' T G : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : ∀ x, Pm T x = TX f θ h M1 X' x) (hG : IsPoly G (GX last M0 M1 X')) :
    (∀ p : MvPolynomial (Fin n) ℂ, (aeval f p : MvPolynomial (Fin n) ℂ) ∈ Ideal.span (Set.range fun i => T i - X i) ↔ p ∈ Ideal.span (Set.range G)) ∧
    ∀ q : MvPolynomial (Fin n) ℂ, (∀ w : W, cmp w q - q ∈ Ideal.span (Set.range fun i => T i - X i)) → ∃ p : MvPolynomial (Fin n) ℂ, q - aeval f p ∈ Ideal.span (Set.range fun i => T i - X i)
```

Differences and notes:

- Reader: `one_forms` SAME, for the step of the proof that cites Solomon: an invariant one-form is the sum of the (q_i o pi) df_i. It is for the groups with the condition (D), and it is not the theorem of Solomon for all p-forms and all reflection groups. `quotient` STRONGER: X is any polynomial map, not only an element of X_k. The kernel J_X and the surjectivity onto the invariant classes are the isomorphism.
- The isomorphism is stated in two parts: the kernel, and the surjectivity onto the classes that `W` fixes. `TX X` is `T_X`, and `GX X` is `G_X`.
- `one_forms` is the step of the printed proof that cites a theorem of Solomon. It has its own proof here, for the groups with (D).

## Proposition 9.4

Printed text:

> Let $W$, $k$, $\omega$ and $c$ be as in Theorem 3.1. Let $X \in \mathcal X_k$ be such that $T = T_X$ is a system, let $v \in V^T$, and let $\Phi \colon \mathrm{Park}_c(k) \to V^T$ be a map constructed in the proof of Theorem 8.8. Then the multiplicity of $\pi(v)$ as a zero of $G_X$ is the number of $W_v$-orbits in $\Phi^{-1}(v)$, and it is equal to
>
> $$\frac1{|W_v|}\sum_{w \in W_v}\operatorname{mult}_{\operatorname{Fix}(w)}(v) .$$

Status: proved. Lean: `StrongParking.ConstructedMaps.orbit_multiplicity` (file `Remarks/ConstructedMaps.lean`), `StrongParking.LocalMultiplicity.local_multiplicity` (file `Remarks/OrbitEquationMultiplicity.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem local_multiplicity (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {m : ℕ} {Y T G : Fin n → MvPolynomial (Fin n) ℂ} (hY : Y ∈ XX d h (m + 1))
    (hT : ∀ x, Pm T x = TX f θ h M1 Y x) (hG : IsPoly G (GX last M0 M1 Y)) (hs : IsSys W ((m + 1) * h + 1) T)
    {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) {T' : Fin n → MvPolynomial (Fin n) ℂ} (hT' : IsGoodMap W ((m + 1) * h + 1) T')
    {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ} (hΦ : PLF1.IsDeformMap c m ω T T' Φ) {v : Fin n → ℂ} (hv : v ∈ FixT T) :
    mlt G (Pm f v) = {O | ∃ a, (a ∈ LPark c (m + 1) ∧ Φ a = v) ∧ O = {b | ∃ w : W, mat w *ᵥ v = v ∧ b = Ract w a}}.ncard ∧
    ∀ (r : W → ℕ) (B : ∀ w, Matrix (Fin n) (Fin (r w)) ℂ) (A : ∀ w, Matrix (Fin (r w)) (Fin n) ℂ), (∀ w : W, mat w *ᵥ v = v → PLF1.IsCoord (FixW w) (B w) (A w)) →
      (mlt G (Pm f v) : ℚ) = 1 / ({w : W | mat w *ᵥ v = v}.ncard : ℚ) * ∑ᶠ w ∈ {w : W | mat w *ᵥ v = v}, (PARKDEGEN.mult (PLF1.resT (B w) (A w) T) (A w *ᵥ v) : ℚ)
```

Differences and notes:

- Reader, compared with the printed statement: STRONGER. It has both equalities, for every limit map along any filter at 0.
- `hΦ` says that `Φ` is a limit map for the deformation of `T` to a reduced system. The maps constructed in the proof of Theorem 8.8 have this property (`constructed_deform`).
- `orbit_multiplicity` is the proposition with the constructed maps in the hypothesis (`IsProofMap`, in the entry on the proof of Theorem 8.8). Reader: SAME, for both claims; it says too that a constructed map exists. `Y` is the `X` of the print:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem orbit_multiplicity (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {m : ℕ} {Y T G : Fin n → MvPolynomial (Fin n) ℂ} (hY : Y ∈ XX d h (m + 1))
    (hT : ∀ x, Pm T x = TX f θ h M1 Y x) (hG : IsPoly G (GX last M0 M1 Y)) (hs : IsSys W ((m + 1) * h + 1) T)
    {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) :
    (∃ Φ, IsProofMap c m h ω T Φ) ∧
    ∀ Φ, IsProofMap c m h ω T Φ → ∀ v ∈ FixT T,
      mlt G (Pm f v) = {O | ∃ p, (p ∈ LPark c (m + 1) ∧ Φ p = v) ∧ O = {q | ∃ w : W, mat w *ᵥ v = v ∧ q = Ract w p}}.ncard ∧
      ∀ (r : W → ℕ) (B : ∀ w, Matrix (Fin n) (Fin (r w)) ℂ) (A : ∀ w, Matrix (Fin (r w)) (Fin n) ℂ), (∀ w : W, mat w *ᵥ v = v → PLF1.IsCoord (FixW w) (B w) (A w)) →
        (mlt G (Pm f v) : ℚ) = 1 / ({w : W | mat w *ᵥ v = v}.ncard : ℚ) * ∑ᶠ w ∈ {w : W | mat w *ᵥ v = v}, (PARKDEGEN.mult (PLF1.resT (B w) (A w) T) (A w *ᵥ v) : ℚ)
```

- The first equality counts the sets `O`, which are the orbits of the stabilizer of `v` in the fibre of `Φ` over `v`. In the second equality `mult (resT ...)` is the multiplicity of `v` in `Fix(w)`, for each choice of coordinates on `Fix(w)`.
- The text after the proof on Example 2.1 is in the next entries. The module `Remarks/OrbitMultiplicityExample.lean` has one value of it, the multiplicity 2 at the image of `(s,s,s)`, proved by the orbits.

## Text of the proof of Proposition 9.4: the family of the deformation

Printed text:

> By Theorem 9.2 (1), $T_1 = T_{X_1}$ with $X_1 \in \mathcal X_k$. Put $X_t := (1-t)X + tX_1$. Then $T_t = T_{X_t}$ and $G_{X_t} = (1-t)G_X + tG_{X_1}$.

Status: proved. Lean: `StrongParking.ConstructedMaps.family_line` (file `Remarks/ConstructedMaps.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem family_line (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {m : ℕ} {Y T T₁ : Fin n → MvPolynomial (Fin n) ℂ} (hY : Y ∈ XX d h (m + 1))
    (hT : ∀ x, Pm T x = TX f θ h M1 Y x) (hT₁ : IsGoodMap W ((m + 1) * h + 1) T₁) :
    ∃ Y₁ ∈ XX d h (m + 1), (∀ x, Pm T₁ x = TX f θ h M1 Y₁ x) ∧ ∀ t : ℝ, line Y Y₁ t ∈ XX d h (m + 1) ∧ (∀ x, Pm (line T T₁ t) x = TX f θ h M1 (line Y Y₁ t) x) ∧
      ∀ s, GX last M0 M1 (line Y Y₁ t) s = (1 - (t : ℂ)) • GX last M0 M1 Y s + (t : ℂ) • GX last M0 M1 Y₁ s
```

Differences and notes:

- Reader: SAME, for every real `t`; it says too that `X_t` is in `𝒳_k`. `Y` is the `X` of the print.

## Text after Proposition 9.4: the point (s,s,s) of Example 2.1

Printed text:

> For example, let $T$ be the system of Example 2.1 and $v = (s,s,s)$ with $3s^4 = 1$. Then $W_v = S_3$. The multiplicity of $v$ is $4$ in $V$, $2$ in the plane fixed by a transposition and $1$ in the line fixed by an element of order three. So $\pi(v)$ has the multiplicity $\frac16(4 + 3 \cdot 2 + 2 \cdot 1) = 2$, and the two orbits are those of one and of three parking functions in the example.

Status: proved. Lean: `StrongParking.OrbitMeanExample.stabilizer_S3`, `StrongParking.OrbitMeanExample.multiplicities`, `StrongParking.OrbitMeanExample.mean_formula`, `StrongParking.OrbitMeanExample.two_orbits` (file `Remarks/OrbitMeanExample.lean`).

Formal text:

```lean
local notation "W" => P6R95.cx W4
local notation "E" => HXP6R95Aux.e W4
theorem stabilizer_S3 {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    ∃ φ : Equiv.Perm (Fin 3) →* W, Function.Injective φ ∧ Set.range φ = {w : W | ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0]} ∧
      ∀ σ x i, (ComplexParking.mat (φ σ) *ᵥ x) i = x (σ.symm i)
theorem multiplicities {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    PARKDEGEN.mult Tex ![s0, s0, s0] = 4 ∧
    ∀ w : W, ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] → (orderOf w = 1 ∨ orderOf w = 2 ∨ orderOf w = 3) ∧
      finrank ℂ (Printed.FixW w) = (if orderOf w = 1 then 3 else if orderOf w = 2 then 2 else 1) ∧
      ∀ (r : ℕ) (B : Matrix (Fin 3) (Fin r) ℂ) (A : Matrix (Fin r) (Fin 3) ℂ), PLF1.IsCoord (Printed.FixW w) B A →
        PARKDEGEN.mult (PLF1.resT B A Tex) (A *ᵥ ![s0, s0, s0]) = (if orderOf w = 1 then 4 else if orderOf w = 2 then 2 else 1)
theorem mean_formula {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    let Stab : Set W := {w | ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0]}
    (Stab.ncard = 6 ∧ {w ∈ Stab | orderOf w = 1}.ncard = 1 ∧ {w ∈ Stab | orderOf w = 2}.ncard = 3 ∧ {w ∈ Stab | orderOf w = 3}.ncard = 2) ∧
    (∀ (r : W → ℕ) (B : ∀ w, Matrix (Fin 3) (Fin (r w)) ℂ) (A : ∀ w, Matrix (Fin (r w)) (Fin 3) ℂ), (∀ w ∈ Stab, PLF1.IsCoord (Printed.FixW w) (B w) (A w)) →
      ∑ᶠ w ∈ Stab, (PARKDEGEN.mult (PLF1.resT (B w) (A w) Tex) (A w *ᵥ ![s0, s0, s0]) : ℚ) = 4 + 3 * 2 + 2 * 1) ∧
    (∃ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
      (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 ∧ Printed.IsPencil f θ last M0 M1 ∧
        Y ∈ Printed.XX d 4 1 ∧ (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) ∧ Printed.IsPoly G (Printed.GX last M0 M1 Y)) ∧
    ∀ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
      (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 → Printed.IsPencil f θ last M0 M1 →
        Y ∈ Printed.XX d 4 1 → (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) → Printed.IsPoly G (Printed.GX last M0 M1 Y) →
        (Printed.mlt G (Printed.Pm f ![s0, s0, s0]) : ℚ) = 1 / 6 * (4 + 3 * 2 + 2 * 1) ∧ Printed.mlt G (Printed.Pm f ![s0, s0, s0]) = 2
theorem two_orbits {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    (∃ T' Φ, IsGoodMap W 5 T' ∧ IsDeformMap (E c) 0 (om 1 4) Tex T' Φ) ∧
    ∀ T' Φ, IsGoodMap W 5 T' → IsDeformMap (E c) 0 (om 1 4) Tex T' Φ →
      let F := {a | a ∈ LPark (E c) 1 ∧ Φ a = ![s0, s0, s0]}
      let Orb := {O | ∃ a ∈ F, O = {b | ∃ w : W, ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] ∧ b = Ract w a}}
      Orb.ncard = 2 ∧ ∃ a0 ∈ F, Orb = {{a0}, F \ {a0}} ∧ ({a0} : Set _).ncard = 1 ∧ (F \ {a0}).ncard = 3
```

Differences and notes:

- Reader: SAME for each of the four theorems, each for its sentence. `multiplicities` has the dimensions 3, 2, 1 of the fixed spaces and the orders of the elements too, `mean_formula` has the numbers 1, 3, 2 of these elements and the existence of the data (invariants, basic fields, pencil, `X`, `G_X`), and `two_orbits` says that a limit map exists.
- `P6R95.cx W4` is the group of the example as a group of complex matrices, and `Tex` is the system. `two_orbits` is stated for a Coxeter element `c`, for `ω = exp(2πi/4)` and for every limit map; by `constructed_deform` the maps constructed in the proof of Theorem 8.8 are limit maps.
- Not stated: the sentence before it, that the formula contains neither `Φ` nor `c`. The next paragraph of the paper is in the next entry.

## Text after Proposition 9.4: all zeros of G_X in Example 2.1

Printed text:

> We now count all zeros of $G_X$ in this example. The $16$ fixed points of multiplicity four form four $W$-orbits, and each of these contains exactly one point $(s,s,s)$. The other $61$ fixed points are simple, also in every fixed space $\operatorname{Fix}(w)$ that contains them, so their images are simple zeros of $G_X$. They form $1 + 2 + 3$ orbits: the origin, two orbits of points with one coordinate different from $0$, and three with two. So $G_X$ has $1 + 2 + 3 + 4 = 10$ distinct zeros. The last four have multiplicity two and the others are simple, so the sum of the multiplicities is $1 + 2 + 3 + 4 \cdot 2 = 14 = N_1$, as in Theorem 9.2 (2).

Status: proved. Lean: `StrongParking.ZeroCountExample.sixteen_points`, `StrongParking.ZeroCountExample.simple_points`, `StrongParking.ZeroCountExample.simple_orbits`, `StrongParking.ZeroCountExample.ten_zeros` (file `Remarks/ZeroCountExample.lean`).

Formal text:

```lean
local notation "W" => P6R95.cx W4
theorem sixteen_points :
    {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4}.ncard = 16 ∧
    {O | ∃ x ∈ {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4}, O = {y | ∃ w : W, y = ComplexParking.mat w *ᵥ x}}.ncard = 4 ∧
    ∀ O ∈ {O | ∃ x ∈ {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4}, O = {y | ∃ w : W, y = ComplexParking.mat w *ᵥ x}}, ∃! v, v ∈ O ∧ ∃ s : ℂ, v = ![s, s, s]
theorem simple_points :
    {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4}.ncard = 61 ∧
    ∀ x ∈ {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4}, PARKDEGEN.mult Tex x = 1 ∧
      ∀ w : W, x ∈ Printed.FixW w → ∀ (r : ℕ) (B : Matrix (Fin 3) (Fin r) ℂ) (A : Matrix (Fin r) (Fin 3) ℂ), PLF1.IsCoord (Printed.FixW w) B A →
        PARKDEGEN.mult (PLF1.resT B A Tex) (A *ᵥ x) = 1
theorem simple_orbits :
    let Orbits (P : Set (Fin 3 → ℂ)) := {O | ∃ x ∈ P, O = {y | ∃ w : W, y = ComplexParking.mat w *ᵥ x}}
    {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4} = {0} ∪ {x | x ∈ VT Tex ∧ ∃! i, x i ≠ 0} ∪ {x | x ∈ VT Tex ∧ ∃! i, x i = 0} ∧
    Orbits {0} = {{0}} ∧ (Orbits {x | x ∈ VT Tex ∧ ∃! i, x i ≠ 0}).ncard = 2 ∧ (Orbits {x | x ∈ VT Tex ∧ ∃! i, x i = 0}).ncard = 3 ∧
    (Orbits {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4}).ncard = 1 + 2 + 3
theorem ten_zeros :
    (∃ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
      (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 ∧ Printed.IsPencil f θ last M0 M1 ∧
        Y ∈ Printed.XX d 4 1 ∧ (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) ∧ Printed.IsPoly G (Printed.GX last M0 M1 Y)) ∧
    ∀ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
      (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 → Printed.IsPencil f θ last M0 M1 →
        Y ∈ Printed.XX d 4 1 → (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) → Printed.IsPoly G (Printed.GX last M0 M1 Y) →
        let Z : Set (Fin 3 → ℂ) := {s | Printed.GX last M0 M1 Y s = 0}
        let π : (Fin 3 → ℂ) → Fin 3 → ℂ := Printed.Pm f
        Z = π '' VT Tex ∧
        (∀ x ∈ VT Tex, PARKDEGEN.mult Tex x ≠ 4 → Printed.mlt G (π x) = 1) ∧
        (∀ x ∈ VT Tex, PARKDEGEN.mult Tex x = 4 → Printed.mlt G (π x) = 2) ∧
        (π '' {0}).ncard = 1 ∧ (π '' {x | x ∈ VT Tex ∧ ∃! i, x i ≠ 0}).ncard = 2 ∧ (π '' {x | x ∈ VT Tex ∧ ∃! i, x i = 0}).ncard = 3 ∧
        (π '' {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4}).ncard = 4 ∧
        Z.ncard = 1 + 2 + 3 + 4 ∧ Z.ncard = 10 ∧
        {s ∈ Z | Printed.mlt G s = 1}.ncard = 1 + 2 + 3 ∧ {s ∈ Z | Printed.mlt G s = 2}.ncard = 4 ∧
        ∑ᶠ s ∈ Z, Printed.mlt G s = 1 + 2 + 3 + 4 * 2 ∧ ∑ᶠ s ∈ Z, Printed.mlt G s = 14 ∧
        ∏ i, ((1 * 4 + d i : ℚ) / d i) = 14
```

Differences and notes:

- Reader: `sixteen_points` SAME, `simple_points` SAME and `simple_orbits` SAME, each for its sentence. `ten_zeros` WEAKER alone: that the points form 1 + 2 + 3 orbits is not in it, because it counts the images under `π`; `simple_orbits` has this sentence. The four theorems together have the paragraph. This reader saw the Lean statements without their comments, and the printed paragraph beside them.
- `P6R95.cx W4` is the group of the example as a group of complex matrices, `Tex` is the system, `VT Tex` is the set of its fixed points, and "simple" is multiplicity 1. "The other" points are the fixed points with a multiplicity different from 4. "With two" coordinates different from 0 is "exactly one coordinate is 0".
- `simple_points` has the multiplicity in `Fix(w)` for all linear coordinates `B`, `A` of `Fix(w)`; that each linear subspace has such coordinates is `PLF1.exists_coord` (file `Library/Strong/FibreMarks.lean`).
- `ten_zeros` says that the data (invariants, basic fields, pencil, `X`, `G_X`) exist, and it holds for each choice of them. `Y` is the `X` of the print, and `mlt G s` is the multiplicity of `s` as a zero of `G_X`. `N_1` is written as the product over the degrees.

## Remark 9.5

Printed text:

> (1) The right side of (9.2) is $N_k$ for every $k \ge 1$, so two polynomials in $q$ agree at $q = kh+1$ for every $k \ge 1$, and
>
> $$\sum_{w \in W}q^{\dim\operatorname{Fix}(w)} = \prod_{i=1}^n(q + d_i - 1) .$$
>
> Here we use $|W| = \prod_id_i$ (Step 2 of the proof of Corollary 7.6). For the groups $W$ with (D) this is the formula of Shephard and Todd [Shephard and Todd 1954, Theorem 5.3], which holds for all finite reflection groups. Solomon gave a uniform proof [Solomon 1963].
>
> (2) Let $c$ be as in Theorem 3.1. By part (3) of that theorem the right side of (9.2) is also the number of $W$-orbits in $\mathrm{Park}_c(k)$, so there are $N_k$ orbits. Section 11 treats the set of these orbits.

Status: proved. Lean: `StrongParking.Remark93.remark_9_3`, `StrongParking.Remark93.average` (file `Remarks/S9_3.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem remark_9_3 [Fintype W] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) :
    (∀ k : ℕ, 1 ≤ k → (1 / Fintype.card W : ℚ) * ∑ w : W, ((k * h + 1 : ℕ) : ℚ) ^ dimFix w = ∏ i, ((k * h + d i : ℚ) / d i)) ∧
    (∑ w : W, (Polynomial.X : Polynomial ℚ) ^ dimFix w = ∏ i, (Polynomial.X + Polynomial.C (d i : ℚ) - 1)) ∧
    Fintype.card W = ∏ i, d i ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ (ω : ℂ), IsPrimitiveRoot ω (k * h) → ∀ c : W, HasReg W (ω ^ k)⁻¹ c → ((Orbits c k).ncard : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem average [Fintype W] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : HasReg W (ω ^ (m + 1))⁻¹ c) :
    ∑ w : W, ((m + 1) * h + 1) ^ dimFix w = (Orbits c (m + 1)).ncard * Fintype.card W
```

Differences and notes:

- Reader: `remark_9_3` SAME; `average` SAME for the first sentence of (2).
- `dimFix w` is `dim Fix(w)`, and `Orbits c k` is the set of the `W`-orbits in `Park_c(k)`. The identity of the polynomials is stated in `ℚ[q]`.
- `|W| = ∏ d_i` is the third clause. It is proved here again.
- The sentences on Shephard and Todd and on Solomon are credits and are not stated.

<a id="cherednik-system"></a>
## Section 9.2: the text before Lemma 9.6

Printed text:

> The work of Gordon on rational Cherednik algebras [Gordon 2003; Gordon and Griffeth 2012] gives an injective linear map $\vartheta$ from $V^*$ to the space of the homogeneous polynomials of degree $p$ in $\mathbb C[V]$. The map $\vartheta$ commutes with $W$, and all operators $D_a$ vanish on its image. The image of $\vartheta$ generates an ideal of finite codimension in $\mathbb C[V]$ [Armstrong, Reiner and Rhoades 2015, Appendix A]. Let $T_\vartheta : V \to V$ be the polynomial map with $a(T_\vartheta(x)) = \vartheta(a)(x)$. It commutes with $W$, and $0$ is its only zero, because the ideal has finite codimension. So $T_\vartheta$ is a system of degree $kh+1$.

Status: proved. Lean: `StrongParking.Statement.text_before_9_6`, `StrongParking.Statement.data_exist` (file `StatementCheck.lean`; the proofs are in `Remarks/DunklSystemExists.lean`, `Remarks/CherednikZeros.lean` and `Remarks/CherednikSystem.lean`).

Formal text, in `StatementCheck.lean`:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ}
theorem text_before_9_6 [Fintype W] {α : W → Fin n → ℂ} (hR : RealW W) (hD : IsDuality W h) (hα : IsRoots α) (k : ℕ) :
    (∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt) ∧
    ∀ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt →
      FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range vt)) ∧ IsSys W (k * h + 1) (Tv vt)

theorem data_exist (hR : RealW W) : (∃ α : W → Fin n → ℂ, IsRoots α) ∧ ∃ h, 1 ≤ h ∧ IsDuality W h ∧ ∃ f d θ ds last M0 M1, Setting W f d θ ds last h ∧ IsPencil f θ last M0 M1
```

Differences and notes:

- In `StatementCheck.lean`, `RealW W` says that `W` is a nontrivial finite irreducible group of real orthogonal matrices, generated by its reflections. `IsDuality W h` is (D). `IsRoots α`: `α_r` is orthogonal to the mirror of `r`, and `(α_r, α_r) = 2`. `IsVt α κ N ϑ`: `ϑ` is linear and injective, its values are homogeneous of degree `N`, it commutes with `W`, and the Dunkl operators with the parameter `κ` kill its values. `Tv ϑ` is `T_ϑ`. `IsSys W N T` says that `T` is a system of degree `N`.
- The paper cites the existence of `ϑ` and the finite codimension. Lean proves both, for each such `W` and each `k ≥ 0`, by one argument for all groups and without the theory of Cherednik algebras.
- The order of the proof is the reverse of the print: first 0 is the only zero of `T_ϑ`, and from this the codimension is finite, by the theorem of Hilbert on zeros.
- `data_exist` is not printed as a statement. It says that the hypotheses of these theorems can be met: each such `W` has root vectors, satisfies (D) for some `h ≥ 1`, and has the basic invariants, the basic fields and the matrices of (4.2).

## Lemma 9.6

Printed text:

> The map $\vartheta$ is unique up to a factor in $\mathbb C^*$. If $\mu \in \mathbb C^*$ and $\vartheta_1 = \mu^{kh}\vartheta$, then $V^{T_\vartheta} = \mu V^{T_{\vartheta_1}}$. So the set $V^{T_\vartheta}$ with the actions of $W$ and of multiplication by $\omega$ does not depend on the choice of $\vartheta$, up to isomorphism.

Status: proved. Lean: `StrongParking.Statement.lemma_9_6` (file `StatementCheck.lean`), and `StrongParking.lemma_dunkl` for given maps `ϑ` and `ϑ'`.

Formal text, in `StatementCheck.lean`:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ}
theorem lemma_9_6 [Fintype W] {α : W → Fin n → ℂ} (hR : RealW W) (hD : IsDuality W h) (hα : IsRoots α) {k : ℕ} (hk : 1 ≤ k) :
    (∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt ∧
      ∀ vt', IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt' ↔ ∃ μ : ℂ, μ ≠ 0 ∧ vt' = μ • vt) ∧
    (∀ vt vt1 : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → ∀ μ : ℂ, μ ≠ 0 → vt1 = μ ^ (k * h) • vt →
      FixT (Tv vt) = (fun x => μ • x) '' FixT (Tv vt1)) ∧
    ∀ vt vt' : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt' →
      ∃ F : FixT (Tv vt') ≃ FixT (Tv vt), (∀ (w : W) (x y : FixT (Tv vt')), y.1 = mat w *ᵥ x.1 → (F y).1 = mat w *ᵥ (F x).1) ∧
        ∀ (ω : ℂ) (x y : FixT (Tv vt')), y.1 = ω • x.1 → (F y).1 = ω • (F x).1
```

Formal text, for given maps, in `Statements.lean`:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem lemma_dunkl [Fintype W] (S : Setting W f d θ ds last h) (hW : RealW W) {α : W → Fin n → ℂ} (hα : IsRoots α) {k : ℕ} (hk : 1 ≤ k) :
    (∀ vt vt' : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt' → ∃ μ : ℂ, μ ≠ 0 ∧ vt' = μ • vt) ∧
    (∀ vt vt1 : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → ∀ μ : ℂ, μ ≠ 0 → vt1 = μ ^ (k * h) • vt → FixT (Tv vt) = (fun x => μ • x) '' FixT (Tv vt1)) ∧
    ∀ vt vt' : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt' →
      ∃ μ : ℂ, μ ≠ 0 ∧ Set.BijOn (fun x => μ • x) (FixT (Tv vt')) (FixT (Tv vt)) ∧ (∀ (w : W) x, μ • (mat w *ᵥ x) = mat w *ᵥ (μ • x)) ∧ ∀ (ω : ℂ) (x : Fin n → ℂ), μ • (ω • x) = ω • (μ • x)
```

Differences and notes:

- `lemma_9_6`: the first part says also that `ϑ` exists and that each multiple `μϑ`, `μ ≠ 0`, has its properties. In the third part `F` is the bijection of the two sets of fixed points; it commutes with each `w` and with the multiplication by each number `ω`.
- Reader of `lemma_dunkl`, statement against the print: STRONGER: it does not ask for the finite codimension that the text lists, and the third clause has every scalar in place of `ω`. It does not assert that the map `ϑ` exists; the printed lemma does not assert it either, the text before it takes the map from the literature.
- The two maps `ϑ` and `ϑ'` of the lemma are any maps with the properties that the paper lists before the lemma.

## Corollary 9.7

Printed text:

> The system $T_\vartheta$ is reduced. Let $c$ and $\omega$ be as in Theorem 3.1, for example a Coxeter element and $\omega = e^{2\pi i/(kh)}$. Then there is a bijection $V^{T_\vartheta} \to \mathrm{Park}_c(k)$ that commutes with $W$ and carries multiplication by $\omega$ to $g$.

Status: proved. Lean: `StrongParking.Statement.corollary_9_7` (file `StatementCheck.lean`); for a given map `ϑ` whose image generates an ideal of finite codimension, `StrongParking.corollary_cherednik`, `StrongParking.example_coxeter`, `StrongParking.corollary_cherednik_coxeter`.

Formal text, in `StatementCheck.lean`:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ}
theorem corollary_9_7 [Fintype W] {α : W → Fin n → ℂ} (hR : RealW W) (hD : IsDuality W h) (hα : IsRoots α) (m : ℕ) :
    (∃ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) ∧
    ∀ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt →
      IsSys W ((m + 1) * h + 1) (Tv vt) ∧ IsRed (Tv vt) ∧
      (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ c : W, HasReg W (ω ^ (m + 1))⁻¹ c →
        ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (FixT (Tv vt)) (LPark c (m + 1)) ∧
          (∀ w : W, ∀ x ∈ FixT (Tv vt), mat w *ᵥ x ∈ FixT (Tv vt) ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
          (∀ x ∈ FixT (Tv vt), ω • x ∈ FixT (Tv vt) ∧ Φ (ω • x) = Rgen c (Φ x))) ∧
      ∀ c : W, ShortProofs.S9_5.IsCoxEl W c → ∀ ω : ℂ, ω = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * h)) →
        IsPrimitiveRoot ω ((m + 1) * h) ∧ HasReg W (ω ^ (m + 1))⁻¹ c
```

Formal text, for a given map, in `Statements.lean`:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable [Fintype W] {α : W → Fin n → ℂ} {κ : ℂ} {N : ℕ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ}
theorem corollary_cherednik (S : Setting W f d θ ds last h) (hW : RealW W) (hα : IsRoots α) (m : ℕ)
    (H : IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) (hfin : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range vt))) :
    IsSys W ((m + 1) * h + 1) (Tv vt) ∧ IsRed (Tv vt) ∧
      ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ c : W, HasReg W (ω ^ (m + 1))⁻¹ c →
        ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (FixT (Tv vt)) (LPark c (m + 1)) ∧
          (∀ w : W, ∀ x ∈ FixT (Tv vt), mat w *ᵥ x ∈ FixT (Tv vt) ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
          (∀ x ∈ FixT (Tv vt), ω • x ∈ FixT (Tv vt) ∧ Φ (ω • x) = Rgen c (Φ x))
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem example_coxeter (S : Setting W f d θ ds last h) (hW : RealW W) {c : W} (hc : IsCoxEl W c) (m : ℕ) {ω : ℂ}
    (hω : ω = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * h))) :
    IsPrimitiveRoot ω ((m + 1) * h) ∧ HasReg W (ω ^ (m + 1))⁻¹ c
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem corollary_cherednik_coxeter [Fintype W] {α : W → Fin n → ℂ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ} (S : Setting W f d θ ds last h) (hW : RealW W) (hα : IsRoots α) (m : ℕ)
    (H : IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) (hfin : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range vt)))
    {c : W} (hc : IsCoxEl W c) {ω : ℂ} (hω : ω = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * h))) :
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (FixT (Tv vt)) (LPark c (m + 1)) ∧
      (∀ w : W, ∀ x ∈ FixT (Tv vt), mat w *ᵥ x ∈ FixT (Tv vt) ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
      (∀ x ∈ FixT (Tv vt), ω • x ∈ FixT (Tv vt) ∧ Φ (ω • x) = Rgen c (Φ x))
```

Differences and notes:

- `W` is given in orthonormal coordinates of its real form (`RealW`).
- `corollary_9_7` has no hypothesis on the codimension and says that `ϑ` exists. `k` is `m + 1`. `HasReg W (ω ^ (m + 1))⁻¹ c` says that `c` has an eigenvector on no mirror for `ω^(-k)`; this and the order `kh` of `ω` are the conditions of Theorem 3.1. The last clause says that a Coxeter element and `ω = e^(2πi/(kh))` satisfy them.
- In the other theorems `IsVt` and `hfin` are the properties of `ϑ` that the paper lists before Lemma 9.6.
- The printed example, a Coxeter element `c` with `ω = e^(2πi/(kh))`, is `example_coxeter`, and `corollary_cherednik_coxeter` is the corollary for it. The two theorems are in `Separate.lean`.
- Second proof: `ShortProofs.S9_5.corollary_cherednik_short`, `ShortProofs.S9_5.example_coxeter_short`, `ShortProofs.S9_5.corollary_cherednik_coxeter_short` in `ShortProofs/S9_5.lean`, with the same statements. They follow the printed proof. The statements of the last two are those of `Separate.lean`; that file cannot be imported together with this one, so the file has no line that compares them.

## Proposition 9.8

Printed text:

> **(1)** Let $W$ satisfy (D), let $a^k = 1$, and let $\pi(x) = -ae_n$. Then $x$ is a regular fixed point of $\Theta$, and the eigenvalues of $d\Theta(x)$ are $1 + kd_1, \ldots, 1 + kd_n$.
>
> **(2)** Let $W$ be real. At every regular fixed point $x$ of $T_\vartheta$ we have $dT_\vartheta(x) = (kh+1)\operatorname{id}$.
>
> **(3)** Let $W$ be real and $n \ge 2$. Then $T_\vartheta$ is not a multiple of $\Theta$.

Status: proved. Lean: `StrongParking.Statement.proposition_9_8` (file `StatementCheck.lean`); for a given map `ϑ`, `StrongParking.NewFields.theta_special`, `StrongParking.NewFields.dunkl_regular`, `StrongParking.NewCompare.not_multiple` (files `Remarks/FieldBracketsAndSpectra.lean`, `Remarks/CherednikNotMultiple.lean`).

Formal text, in `StatementCheck.lean`:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ}
theorem proposition_9_8 [Fintype W] {α : W → Fin n → ℂ} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n}
    (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) (m : ℕ) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ, (∀ x, Pm T x = Theta f θ last h M0 M1 (m + 1) x) ∧ IsSys W ((m + 1) * h + 1) T ∧
      (∀ a : ℂ, a ^ (m + 1) = 1 → ∀ x, Pm f x = (-a) • en last →
        x ∈ FixT T ∧ Regular W x ∧ (dT T x).charpoly = ∏ i, (Polynomial.X - Polynomial.C (1 + ((m + 1 : ℕ) : ℂ) * d i))) ∧
      (RealW W → IsRoots α →
        (∃ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) ∧
        ∀ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt →
          (∀ x ∈ FixT (Tv vt), Regular W x → dT (Tv vt) x = (((m + 1 : ℕ) : ℂ) * h + 1) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
          (2 ≤ n → ∀ μ : ℂ, Tv vt ≠ fun i => C μ * T i))
```

Formal text, for a given map:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem theta_special (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ x, Pm T x = Theta f θ last h M0 M1 k x)
    {a : ℂ} (ha : a ^ k = 1) {x : Fin n → ℂ} (hx : Pm f x = (-a) • en last) :
    x ∈ FixT T ∧ IsUnit (Jac f x).det ∧ Jac f x * dT T x = diagonal (fun i => 1 + (k : ℂ) * d i) * Jac f x ∧ (dT T x).charpoly = ∏ i, (Polynomial.X - Polynomial.C (1 + (k : ℂ) * d i))
theorem dunkl_regular [Fintype W] {α : W → Fin n → ℂ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ} (S : Setting W f d θ ds last h) (hW : RealW W) (hα : IsRoots α) (m : ℕ)
    (H : IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) {x : Fin n → ℂ} (hx : x ∈ FixT (Tv vt)) (hreg : ∀ r : W, IsRefl r → mat r *ᵥ x ≠ x) :
    dT (Tv vt) x = ((((m + 1 : ℕ) : ℂ) * h + 1)) • (1 : Matrix (Fin n) (Fin n) ℂ)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem not_multiple [Fintype W] {α : W → Fin n → ℂ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ} (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (hW : RealW W) (hα : IsRoots α)
    (hn : 2 ≤ n) (m : ℕ) (H : IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ x, Pm T x = Theta f θ last h M0 M1 (m + 1) x) (μ : ℂ) :
    Tv vt ≠ fun i => C μ * T i
```

Differences and notes:

- Reader: `theta_special` SAME, for part (1). "Regular" is stated as det J(x) not 0; this is the same, because J(x)w = J(x) if w fixes x. `dunkl_regular` SAME, for part (2). The map vartheta is given in both. `not_multiple` SAME, for part (3). The map vartheta is given in both.
- `proposition_9_8` has the three parts in one theorem, with the existence of `ϑ`. `T` is the list of the coordinates of `Θ` as polynomials. `Setting` is (D) with a choice of the basic invariants and the basic fields, and `IsPencil` defines the matrices of (4.2). The theorem takes these matrices as given. They exist for each `Setting`: this is `pencil_exists` in `Library/ParkingSpace/ParkingMap.lean`. `data_exist` gives all the data for each real `W`. "The eigenvalues are" is a statement on the characteristic polynomial.
- In `dunkl_regular` and `not_multiple` the map `ϑ` is given (`IsVt`): the statements (2) and (3) are about every `ϑ` with the properties that the paper lists. `Tv vt` is `T_ϑ`.
- `k` is `m + 1` in (2) and (3).

## Theorem 10.1

Printed text:

> Let $u$ be an integer prime to $kh$, and let $\omega = \omega_0^u$. The following statements are equivalent.
>
> **(1)** For every reduced system $T$ there is a $W$-equivariant bijection $V^T \to \mathrm{Park}_c(k)$ that carries multiplication by $\omega$ to $g$.
>
> **(2)** The elements $c^u$ and $c$ are conjugate in $W$.
>
> **(3)** For some $i$, $u \equiv d^{\ast}_i + 1$ modulo $h$.
>
> **(4)** The automorphism $\sigma_u$ fixes every element of $\mathbb Q_W$, and $\mathbb Q_W \subset \mathbb Q(\zeta)$.
>
> **(5)** For some system $T$ there is a $W$-equivariant injective map $\Phi \colon \mathrm{Park}_c(k) \to V^T$ with $\Phi(gp) = \omega\,\Phi(p)$ for all $p$.
>
> **(6)** The number $\omega^{-k}$ is an eigenvalue of $c$.
>
> If $W$ is real, (3) says that $u$ is congruent modulo $h$ to an exponent $d_i - 1$ of $W$.

Status: proved. Lean: `StrongParking.roots_main`, `StrongParking.real_exponents`.

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem roots_main (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) {c : W} (hc : IsRegEl c (ze h)⁻¹) (m : ℕ) {u : ℤ}
    (hu : IsCoprime u (((m + 1) * h : ℕ) : ℤ)) :
    List.TFAE [BijAll h m c (om (m + 1) h ^ u), InjSome h m c (om (m + 1) h ^ u), IsEig c ((om (m + 1) h ^ u) ^ (m + 1))⁻¹, IsConj (c ^ u) c, FixesQW W h u,
      ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)]]
```

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem real_exponents (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) (hR : IsRealGroup W) (u : ℤ) :
    (∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)]) ↔ ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (h : ℤ)]
```

Differences and notes:

- Reader, statement against the print: SAME.
- The order of the equivalent statements in Lean is (1), (5), (6), (2), (4), (3) of the print.
- `real_exponents` is the last sentence of the theorem.

## Lemma 10.2

Printed text:

> Let $c'$ be a regular element of order $h$, let $\omega$ be a primitive root of unity of order $kh$, and let $T$ be a system. Let $\Phi \colon \mathrm{Park}_{c'}(k) \to V^T$ be an injective $W$-equivariant map with $\Phi(gp) = \omega\,\Phi(p)$ for all $p$. Then $c'$ is $\omega^{-k}$-regular.

Status: proved. Lean: `StrongParking.roots_free`.

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem roots_free (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c' : W} (hc : ∃ ξ : ℂ, IsRegEl c' ξ) (ho : orderOf c' = h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h))
    {θ : Fin n → MvPolynomial (Fin n) ℂ} (_hθ : IsSystem W ((m + 1) * h + 1) θ) {F : Set W × (Fin (m + 2) → W) → (Fin n → ℂ)} (_hF0 : Set.MapsTo F (LPark c' (m + 1)) (VT θ))
    (hF : Set.InjOn F (LPark c' (m + 1))) (hFW : ∀ w : W, ∀ p ∈ LPark c' (m + 1), F (Ract w p) = mat w *ᵥ F p) (hFg : ∀ p ∈ LPark c' (m + 1), F (Rgen c' p) = ω • F p) :
    IsRegEl c' (ω ^ (m + 1))⁻¹
```

Differences and notes:

- Reader, statement against the print: SAME.
- No difference in content.

## Lemma 10.3

Printed text:

> Let $s$ be prime to $h$, and let $\zeta^{-s}$ be an eigenvalue of $c$. Then $\mathbb Q_W \subset \mathbb Q(\zeta)$, and $\sigma_s$ fixes every element of $\mathbb Q_W$.

Status: proved. Lean: `StrongParking.roots_field`.

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem roots_field (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (ze h)⁻¹) {s : ℤ} (hs : IsCoprime s (h : ℤ)) (H : IsEig c (ze h ^ s)⁻¹) : FixesQW W h s
```

Differences and notes:

- Reader, statement against the print: SAME.
- No difference in content.

## Remark 10.4

Printed text:

> If $\omega^{-k}$ is not an eigenvalue of $c$, then the single element $cg^k$ distinguishes the two actions. By (10.1) for $\omega_0$ and Lemma 4.5 it has $kh+1$ fixed points in $\mathrm{Park}_c(k)$. On $V^T$ the corresponding element acts as $\omega^kc$, and for every system $T$ its only fixed point is $0$.

Status: proved. Lean: `StrongParking.Remark104.remark_10_4` (file `Remarks/S10_4.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem remark_10_4 (S : Setting W f d θ ds last h) {c : W} (hc : HasReg W (ze h)⁻¹ c) (m : ℕ) :
    {a | a ∈ LPark c (m + 1) ∧ Ract c ((rotG c)^[m + 1] a) = a}.ncard = (m + 1) * h + 1 ∧
    ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ¬ IsEig c (ω ^ (m + 1))⁻¹ → ∀ T, IsSys W ((m + 1) * h + 1) T →
      {x | x ∈ FixT T ∧ ω ^ (m + 1) • mat c *ᵥ x = x} = {0} ∧
      ¬ ∃ Φ : Set W × (Fin (m + 2) → W) → (Fin n → ℂ), Set.MapsTo Φ (LPark c (m + 1)) (FixT T) ∧ Set.InjOn Φ (LPark c (m + 1)) ∧
        (∀ p ∈ LPark c (m + 1), Φ (Ract c p) = mat c *ᵥ Φ p) ∧ ∀ p ∈ LPark c (m + 1), Φ (rotG c p) = ω • Φ p
```

Differences and notes:

- Reader: STRONGER. It also says that no injective map that commutes with `c` and carries `g` to the multiplication by `ω` exists.
- "(6) fails" is the hypothesis that `ω^(-k)` is not an eigenvalue of `c`, for a primitive root of unity `ω` of order `kh`.

## Corollary 10.5

Printed text:

> Let $u$ be prime to $kh$. For every reduced system $T$ there is a $W$-equivariant bijection $V^T \to \mathrm{Park}_{c^u}(k)$ that carries multiplication by $\omega_0^u$ to $g$. For $s$ and $t$ prime to $h$, there is a bijection $\mathrm{Park}_{c^s}(k) \to \mathrm{Park}_{c^t}(k)$ that commutes with $W$ and $g$ if and only if $c^s$ and $c^t$ are conjugate in $W$.

Status: proved. Lean: `StrongParking.roots_allroots`.

Formal text:

```lean
theorem roots_allroots {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : WellGen.IsRegEl c (ze h)⁻¹) (m : ℕ) :
    (∀ u : ℤ, IsCoprime u (((m + 1) * h : ℕ) : ℤ) → BijAll h m (c ^ u) (om (m + 1) h ^ u)) ∧
    ∀ s t : ℤ, IsCoprime s (h : ℤ) → IsCoprime t (h : ℤ) → (ParkIso m (c ^ s) (c ^ t) ↔ IsConj (c ^ s) (c ^ t))
```

Differences and notes:

- Reader, statement against the print: SAME.
- No difference in content.

## Corollary 10.6

Printed text:

> **(1)** The set $U_W$ is a subgroup of $(\mathbb Z/h)^\times$, and $u \mapsto \sigma_u$ is an isomorphism of $U_W$ onto the Galois group of $\mathbb Q(\zeta)$ over $\mathbb Q_W$.
>
> **(2)** The coefficients of the characteristic polynomial of $c$ generate $\mathbb Q_W$.
>
> **(3)** $[\mathbb Q_W : \mathbb Q] = \varphi(h)/|U_W|$, and this is the number of conjugacy classes of regular elements of order $h$ in $W$. It is also the number of isomorphism classes of the $W \times C_{kh}$-sets $\mathrm{Park}_{c'}(k)$ for these elements $c'$.
>
> **(4)** Of the $\varphi(kh)$ primitive roots of unity of order $kh$, exactly $\varphi(kh)/[\mathbb Q_W : \mathbb Q]$ satisfy the conditions of Theorem 10.1 for $c$.

Status: proved. Lean: `StrongParking.galois_one`, `StrongParking.galois_two`, `StrongParking.galois_three`, `StrongParking.galois_four`.

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem galois_one (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) :
    ∃ H : Subgroup (ZMod h)ˣ, (∀ u : (ZMod h)ˣ, u ∈ H ↔ ∃ i, (u : ZMod h) = (ds i : ZMod h) + 1) ∧
      ∃ hle : QW W ≤ Kz h, ∃ e : H ≃* (Kz h ≃ₐ[IntermediateField.restrict hle] Kz h), ∀ u : H, e u (zK h) = zK h ^ ((u : (ZMod h)ˣ) : ZMod h).val
```

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem galois_two (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (ze h)⁻¹) :
    IntermediateField.adjoin ℚ (Set.range (mat c).charpoly.coeff) = QW W
```

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem galois_three (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) :
    finrank ℚ (QW W) * Set.ncard {u : (ZMod h)ˣ | ∃ i, (u : ZMod h) = (ds i : ZMod h) + 1} = h.totient ∧
    Set.ncard {C : ConjClasses W | ∃ c : RegOf W h, ConjClasses.mk c.1 = C} = finrank ℚ (QW W) ∧
    ∀ m : ℕ, ∃ s : Setoid (RegOf W h), (∀ a b, s a b ↔ ParkIso m a.1 b.1) ∧ Nat.card (Quotient s) = finrank ℚ (QW W)
```

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (GL (Fin n) ℂ)}
theorem galois_four (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (ze h)⁻¹) (m : ℕ) :
    Set.ncard {ω : ℂ | IsPrimitiveRoot ω ((m + 1) * h) ∧ BijAll h m c ω} * finrank ℚ (QW W) = ((m + 1) * h).totient
```

Differences and notes:

- One Lean theorem for each of the four parts.
- Second proof: `ShortProofs.S10_6.galois_one_short`, `ShortProofs.S10_6.galois_two_short`, `ShortProofs.S10_6.galois_three_short`, `ShortProofs.S10_6.galois_four_short` in `ShortProofs/S10_6.lean`, with the same statements. They follow the printed proof.

## Corollary 10.7

Printed text:

> Let $W$ be real. The conditions of Theorem 10.1 hold for every primitive root of unity of order $kh$ if and only if $W$ is a Weyl group.

Status: proved. Lean: `StrongParking.roots_weyl`, `StrongParking.coxeter_regular`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)}
theorem roots_weyl {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hW : NCCount.IsFinIrrRefl W) {c : W} (hc : NCCount.IsCoxeterElt W c)
    {c' : P6R95.cx W} (hR : WellGen.IsRegEl c' (ze (orderOf c))⁻¹) {ds : Fin n → ℕ} (hds : IsCodegrees (P6R95.cx W) ds) (m : ℕ) :
    List.TFAE [
      ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) → BijAll (orderOf c) m c' ω,
      ∀ u : ℤ, IsCoprime u (((m + 1) * orderOf c : ℕ) : ℤ) →
        BijAll (orderOf c) m c' (om (m + 1) (orderOf c) ^ u) ∧
        InjSome (orderOf c) m c' (om (m + 1) (orderOf c) ^ u) ∧
        IsEig c' ((om (m + 1) (orderOf c) ^ u) ^ (m + 1))⁻¹ ∧
        IsConj (c' ^ u) c' ∧
        FixesQW (P6R95.cx W) (orderOf c) u ∧
        ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (orderOf c : ℤ)],
      QW (P6R95.cx W) = ⊥,
      IsWeylGroup W]
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)}
theorem coxeter_regular {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hW : NCCount.IsFinIrrRefl W) {c : W} (hc : NCCount.IsCoxeterElt W c) :
    WellGen.IsRegEl (⟨GSTRONG.cρ W c, c, rfl⟩ : P6R95.cx W) (ze (orderOf c))⁻¹
```

Differences and notes:

- Reader, statement against the print: STRONGER: two more equivalent conditions, the bijection for all roots of unity and `ℚ_W = ℚ`. "Weyl group" is: generated by the reflections of a reduced crystallographic root system that spans the space.
- The regular element of the print is `c'` in Lean, and `c` is a Coxeter element, which gives `h`. `coxeter_regular` says that `c` itself is such an element.

## Example 10.8

Printed text:

> Let $u$ be prime to $kh$. The exponents of $I_2(m)$ are $1$ and $m-1$, so $\omega_0^u$ satisfies the conditions if and only if $u \equiv \pm1$ modulo $m$. The exponents of $H_3$ are $1, 5, 9$ and $h = 10$, so the condition is $u \equiv \pm1$ modulo $10$. The exponents of $H_4$ are $1, 11, 19, 29$ and $h = 30$, so the condition is $u \equiv \pm1$ or $u \equiv \pm11$ modulo $30$. For $H_3$, $k = 1$ and $u = 3$, the element $cg$ has $11$ fixed points in $\mathrm{Park}_c(1)$, and $\omega_0^3c$ has one fixed point in $V^T$ for every system $T$. With $c^3$ in place of $c$ the bijection exists for every reduced system.
>
> The group $G(3,1,2)$ has the degrees $3, 6$ and the codegrees $3, 0$. So $U_W = \{1\}$, and $\omega_0^{-1}$ does not satisfy the conditions: complex conjugation does not fix $\mathbb Q_W = \mathbb Q(e^{2\pi i/3})$.

Status: proved. Lean: `StrongParking.ExampleGalois.example_I2`, `StrongParking.ExampleGalois.example_H3`, `StrongParking.ExampleGalois.example_H4`, `StrongParking.ExampleGalois.example_G312`. File: `ExampleGalois.lean`.

Formal text:

```lean
theorem example_I2 {m : ℕ} (hm : 3 ≤ m) :
    -- the group of the rotations and the reflections `(z, w) ↦ (a⁻¹ w, a z)`, `a^m = 1`
    (IsCRG (Printed.Dih m) ∧ IsDuality (Printed.Dih m) m ∧ (∃ d, IsDegrees (Printed.Dih m) d) ∧ (∀ d, IsDegrees (Printed.Dih m) d → Finset.univ.val.map (fun i => (d i : ℤ) - 1) = {1, (m : ℤ) - 1}) ∧
      ((∃ ds, IsCodegrees (Printed.Dih m) ds) ∧ ∀ ds, IsCodegrees (Printed.Dih m) ds → Finset.univ.val.map ds = {m - 2, 0}) ∧
      (∃ c, IsRegEl (W := Printed.Dih m) c (Galois.ze m)⁻¹) ∧
      ∀ c, IsRegEl (W := Printed.Dih m) c (Galois.ze m)⁻¹ → ∀ ds, IsCodegrees (Printed.Dih m) ds → ∀ (k : ℕ) (u : ℤ), IsCoprime u (((k + 1) * m : ℕ) : ℤ) →
        List.TFAE [BijAll m k c (om (k + 1) m ^ u), InjSome m k c (om (k + 1) m ^ u), IsEig c ((om (k + 1) m ^ u) ^ (k + 1))⁻¹, IsConj (c ^ u) c, FixesQW (Printed.Dih m) m u,
          ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (m : ℤ)], u ≡ 1 [ZMOD m] ∨ u ≡ -1 [ZMOD m]]) ∧
    -- each real reflection group with two simple reflections whose product has the order `m`
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (α : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (s : Fin 2 → W), NCCount.IsFinIrrRefl W → NCL.Sys W α s →
      orderOf (s 0 * s 1) = m →
      (∃ d, IsDegrees (P6R95.cx W) d) ∧ (∀ d, IsDegrees (P6R95.cx W) d → Finset.univ.val.map (fun i => (d i : ℤ) - 1) = {1, (m : ℤ) - 1}) ∧
      ((∃ ds, IsCodegrees (P6R95.cx W) ds) ∧ ∀ ds, IsCodegrees (P6R95.cx W) ds → Finset.univ.val.map ds = {m - 2, 0}) ∧
      ∀ c : W, NCCount.IsCoxeterElt W c → orderOf c = m ∧ IsRegEl (HXP6R95Aux.e W c) (Galois.ze m)⁻¹ ∧
        ∀ ds, IsCodegrees (P6R95.cx W) ds → ∀ (k : ℕ) (u : ℤ), IsCoprime u (((k + 1) * m : ℕ) : ℤ) →
        List.TFAE [BijAll m k (HXP6R95Aux.e W c) (om (k + 1) m ^ u), InjSome m k (HXP6R95Aux.e W c) (om (k + 1) m ^ u), IsEig (HXP6R95Aux.e W c) ((om (k + 1) m ^ u) ^ (k + 1))⁻¹,
          IsConj (HXP6R95Aux.e W c ^ u) (HXP6R95Aux.e W c), FixesQW (P6R95.cx W) m u, ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (m : ℤ)], u ≡ 1 [ZMOD m] ∨ u ≡ -1 [ZMOD m]]
```

Formal text:

```lean
theorem example_H3 :
    (∃ (W : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))) (α : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (s : Fin 3 → W),
      NCCount.IsFinIrrRefl W ∧ NCL.Sys W α s ∧ orderOf (s 0 * s 1) = 5 ∧ orderOf (s 1 * s 2) = 3 ∧ orderOf (s 0 * s 2) = 2) ∧
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))) (α : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (s : Fin 3 → W), NCCount.IsFinIrrRefl W → NCL.Sys W α s →
      orderOf (s 0 * s 1) = 5 → orderOf (s 1 * s 2) = 3 → orderOf (s 0 * s 2) = 2 →
      -- the exponents
      (∃ d, IsDegrees (P6R95.cx W) d) ∧ (∀ d, IsDegrees (P6R95.cx W) d → Finset.univ.val.map (fun i => (d i : ℤ) - 1) = {1, 5, 9}) ∧
      ((∃ ds, IsCodegrees (P6R95.cx W) ds) ∧ ∀ ds, IsCodegrees (P6R95.cx W) ds → Finset.univ.val.map ds = {8, 4, 0}) ∧
      (∃ c : W, NCCount.IsCoxeterElt W c) ∧
      ∀ c : W, NCCount.IsCoxeterElt W c → orderOf c = 10 ∧ IsRegEl (HXP6R95Aux.e W c) (Galois.ze 10)⁻¹ ∧
        -- the condition
        (∀ ds, IsCodegrees (P6R95.cx W) ds → ∀ (k : ℕ) (u : ℤ), IsCoprime u (((k + 1) * 10 : ℕ) : ℤ) →
          List.TFAE [BijAll 10 k (HXP6R95Aux.e W c) (om (k + 1) 10 ^ u), InjSome 10 k (HXP6R95Aux.e W c) (om (k + 1) 10 ^ u), IsEig (HXP6R95Aux.e W c) ((om (k + 1) 10 ^ u) ^ (k + 1))⁻¹,
            IsConj (HXP6R95Aux.e W c ^ u) (HXP6R95Aux.e W c), FixesQW (P6R95.cx W) 10 u, ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD ((10 : ℕ) : ℤ)], u ≡ 1 [ZMOD 10] ∨ u ≡ -1 [ZMOD 10]]) ∧
        -- `k = 1` and `u = 3`: the fixed points of `c g`
        {a | a ∈ LPark (HXP6R95Aux.e W c) (0 + 1) ∧ Ract (HXP6R95Aux.e W c) (Rgen (HXP6R95Aux.e W c) a) = a}.ncard = 11 ∧
        (∀ T, IsSystem (P6R95.cx W) 11 T → {x | x ∈ VT T ∧ om 1 10 ^ 3 • (mat (HXP6R95Aux.e W c) *ᵥ x) = x}.ncard = 1) ∧
        -- `c³` in the place of `c`
        BijAll 10 0 (HXP6R95Aux.e W c ^ 3) (om 1 10 ^ 3)
```

Formal text:

```lean
theorem example_H4 :
    (∃ (W : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) (α : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (s : Fin 4 → W),
      NCCount.IsFinIrrRefl W ∧ NCL.Sys W α s ∧ orderOf (s 0 * s 1) = 5 ∧ orderOf (s 1 * s 2) = 3 ∧ orderOf (s 2 * s 3) = 3 ∧
        orderOf (s 0 * s 2) = 2 ∧ orderOf (s 0 * s 3) = 2 ∧ orderOf (s 1 * s 3) = 2) ∧
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) (α : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (s : Fin 4 → W), NCCount.IsFinIrrRefl W → NCL.Sys W α s →
      orderOf (s 0 * s 1) = 5 → orderOf (s 1 * s 2) = 3 → orderOf (s 2 * s 3) = 3 → orderOf (s 0 * s 2) = 2 → orderOf (s 0 * s 3) = 2 → orderOf (s 1 * s 3) = 2 →
      (∃ d, IsDegrees (P6R95.cx W) d) ∧ (∀ d, IsDegrees (P6R95.cx W) d → Finset.univ.val.map (fun i => (d i : ℤ) - 1) = {1, 11, 19, 29}) ∧
      ((∃ ds, IsCodegrees (P6R95.cx W) ds) ∧ ∀ ds, IsCodegrees (P6R95.cx W) ds → Finset.univ.val.map ds = {28, 18, 10, 0}) ∧
      (∃ c : W, NCCount.IsCoxeterElt W c) ∧
      ∀ c : W, NCCount.IsCoxeterElt W c → orderOf c = 30 ∧ IsRegEl (HXP6R95Aux.e W c) (Galois.ze 30)⁻¹ ∧
        ∀ ds, IsCodegrees (P6R95.cx W) ds → ∀ (k : ℕ) (u : ℤ), IsCoprime u (((k + 1) * 30 : ℕ) : ℤ) →
          List.TFAE [BijAll 30 k (HXP6R95Aux.e W c) (om (k + 1) 30 ^ u), InjSome 30 k (HXP6R95Aux.e W c) (om (k + 1) 30 ^ u), IsEig (HXP6R95Aux.e W c) ((om (k + 1) 30 ^ u) ^ (k + 1))⁻¹,
            IsConj (HXP6R95Aux.e W c ^ u) (HXP6R95Aux.e W c), FixesQW (P6R95.cx W) 30 u, ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD ((30 : ℕ) : ℤ)],
            (u ≡ 1 [ZMOD 30] ∨ u ≡ -1 [ZMOD 30]) ∨ u ≡ 11 [ZMOD 30] ∨ u ≡ -11 [ZMOD 30]]
```

Formal text:

```lean
theorem example_G312 :
    -- the group of the monomial matrices with cube roots of unity
    (∀ g : GL (Fin 2) ℂ, g ∈ Fam.G 3 ↔ ∃ a b : ℂ, a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ ((g : Matrix (Fin 2) (Fin 2) ℂ) = !![a, 0; 0, b] ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, a; b, 0])) ∧
    IsCRG (Fam.G 3) ∧ IsDuality (Fam.G 3) 6 ∧
    -- the degrees and the codegrees
    ((∃ d, IsDegrees (Fam.G 3) d) ∧ ∀ d, IsDegrees (Fam.G 3) d → Finset.univ.val.map d = {3, 6}) ∧
    ((∃ ds, IsCodegrees (Fam.G 3) ds) ∧ ∀ ds, IsCodegrees (Fam.G 3) ds → Finset.univ.val.map ds = {3, 0} ∧
      -- `U_W = {1}`
      {u : (ZMod 6)ˣ | ∃ i, (u : ZMod 6) = (ds i : ZMod 6) + 1} = {1}) ∧
    -- `ω_0⁻¹` satisfies none of the conditions
    (∃ c, IsRegEl (W := Fam.G 3) c (Galois.ze 6)⁻¹) ∧
    (∀ c, IsRegEl (W := Fam.G 3) c (Galois.ze 6)⁻¹ → ∀ ds, IsCodegrees (Fam.G 3) ds → ∀ k : ℕ,
      ∀ P ∈ [BijAll 6 k c (om (k + 1) 6 ^ (-1 : ℤ)), InjSome 6 k c (om (k + 1) 6 ^ (-1 : ℤ)), IsEig c ((om (k + 1) 6 ^ (-1 : ℤ)) ^ (k + 1))⁻¹, IsConj (c ^ (-1 : ℤ)) c, FixesQW (Fam.G 3) 6 (-1),
        ∃ i, (-1 : ℤ) ≡ (ds i : ℤ) + 1 [ZMOD ((6 : ℕ) : ℤ)]], ¬ P) ∧
    -- the field, and the complex conjugation
    QW (Fam.G 3) = IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 3)} ∧
    ∃ x ∈ QW (Fam.G 3), (starRingEnd ℂ) x ≠ x
```

Differences and notes:

- "Satisfies the conditions" is the equivalence of the six conditions of Theorem 10.1 with the congruence. `u` is prime to `kh`, as in Theorem 10.1, and `k` is `k + 1` in Lean.
- The types `H_3`, `H_4` and `I_2(m)` are given by the orders of the products of the simple reflections. A group of type `H_3` and one of type `H_4` exist: this is the first part of the two statements. `I_2(m)` is also given by its matrices.
- The codegrees of `I_2(m)`, `H_3` and `H_4` are not in print. Their existence and their values are added, because condition (6) uses them.
- "Complex conjugation does not fix `Q_W`" is stated as: some element of `Q_W` is not equal to its conjugate.

## Proposition 10.9

Printed text:

> Let $W$ be real, let $c$ be a Coxeter element, and let $\sigma$ be an automorphism of the field $\mathbb C$ with $\sigma(\operatorname{tr}(c)) = \operatorname{tr}(c)$. Then $\sigma(\operatorname{tr}(w)) = \operatorname{tr}(w)$ for every $w \in W$, so $\mathbb Q_W = \mathbb Q(\operatorname{tr}(c))$.

Status: proved. Lean: `StrongParking.roots_trace`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}
theorem roots_trace {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hW : NCCount.IsFinIrrRefl W) {c : W} (hc : NCCount.IsCoxeterElt W c) :
    (∀ σ : ℂ ≃+* ℂ, σ (NCL.cmat c.1).trace = (NCL.cmat c.1).trace → ∀ w : W, σ (NCL.cmat w.1).trace = (NCL.cmat w.1).trace) ∧
    ComplexParking.Galois.QW (P6R95.cx W) = IntermediateField.adjoin ℚ {(NCL.cmat c.1).trace}
```

Differences and notes:

- No difference in content.
- Second proof: `ShortProofs.S10_9.roots_trace_short` in `ShortProofs/S10_9.lean`, with the same statement. It follows the printed proof, except that the conjugacy of the products of the simple reflections is not cited: an induction on the tree moves the factors.

## Theorem 11.1

Printed text:

> **(1)** For $k \ge 0$ the set $\mathrm{NC}^{(k)}$ has $N_k = \prod_{i=1}^n \dfrac{kh+d_i}{d_i}$ elements.
>
> **(2)** For $k \ge 0$ the function $\mathrm{Cat}^{(k)}(q)$ is a polynomial in $q$ with non-negative integer coefficients.
>
> **(3)** Let $k \ge 1$, and let $\omega$ be a primitive root of unity of order $kh$. For $j \in \mathbb Z$ the map $g^j$ fixes exactly $\mathrm{Cat}^{(k)}(\omega^j)$ elements of $\mathrm{NC}^{(k)}$. This is the product of the numbers $(kh+d_i)/d_i$ over the $i$ such that $kh$ divides $jd_i$.
>
> **(4)** Let $k \ge 0$, and let $\eta$ be a primitive root of unity of order $(k+1)h$. For $j \in \mathbb Z$ the map $\hat g^j$ fixes exactly $\mathrm{Cat}^{(k)}(\eta^j)$ elements of $\mathrm{NC}^{(k)}$.

Status: proved. Lean: `StrongParking.csp_one`, `StrongParking.csp_two`, `StrongParking.csp_three`, `StrongParking.csp_four`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem csp_one (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (k : ℕ) :
    ((NC c k).ncard : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem csp_two (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) (k : ℕ) :
    ∃! P : Polynomial ℕ, IsCat d h k P
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem csp_three (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h))
    {P : Polynomial ℕ} (hP : IsCat d h (m + 1) P) (j : ℤ) :
    (({v | v ∈ NC c (m + 1) ∧ (rotG c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j)) ∧
    (({v | v ∈ NC c (m + 1) ∧ (rotG c ^ j) v = v}.ncard : ℚ) =
      ∏ i with (((m + 1) * h : ℕ) : ℤ) ∣ j * d i, ((((m + 1 : ℕ) : ℚ) * h + d i) / d i))
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem csp_four (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (k : ℕ) {η : ℂ} (hη : IsPrimitiveRoot η ((k + 1) * h))
    {P : Polynomial ℕ} (hP : IsCat d h k P) (j : ℤ) :
    ({v | v ∈ NC c k ∧ (rotH c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (η ^ j)
```

Differences and notes:

- One Lean theorem for each of the four parts.
- `Sieve.IsCat` is the equation of `Cat^(k)(q)` without denominators.
- The paper prints two proofs of (3) and (4). The first one uses Proposition 11.7; its Lean theorems are `counts_all` (file `Remarks/CountsForAllRoots.lean`) and `counts_again` (file `Remarks/HilbertSeriesCounts.lean`), in the entry on Section 11.4 in the last part of this file. The next proof uses Bézout's theorem; its Lean theorems are `csp_three_short` and `csp_four_short`, and `csp_three` and `csp_four` also count in this way.
- Second proof: `ShortProofs.S11_1.csp_one_short`, `ShortProofs.S11_1.csp_two_short`, `ShortProofs.S11_1.csp_three_short`, `ShortProofs.S11_1.csp_four_short` in `ShortProofs/S11_1.lean`, with the same statements. They follow the printed proof, for (3) and (4) the one with Bézout's theorem, except that the points in the fixed space are counted on the whole space, with the added equations `s_i = 0`.

## Proposition 11.2

Printed text:

> **(1)** Let $k \ge 1$. The label $s \mapsto \mathrm{lab}(s)$ is a bijection from the set of zeros of $A[\psi]$ for $\psi = t^{k+1} - t$ onto $\mathrm{NC}^{(k)}$, and $\mathrm{lab}(\omega_0 * s) = g(\mathrm{lab}(s))$.
>
> **(2)** Let $k \ge 0$. There is a bijection $\mathrm{lab}'$ from the set of zeros of $A[\psi]$ for $\psi = t^{k+1} - 1$ onto $\mathrm{NC}^{(k)}$, and $\mathrm{lab}'(\eta_0 * s) = \hat g(\mathrm{lab}'(s))$.

Status: proved. Lean: `StrongParking.proposition_tuples_label`, `StrongParking.proposition_tuples_two`, `ComplexParking.Printed.LabelCov.isLab_iff` (file `Library/Main/LabelsOnCover.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem proposition_tuples_label (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ}
    (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last) (m : ℕ) :
    ∃ lab : (Fin n → ℂ) → Fin (m + 2) → W,
      (∀ s, Apsi last M0 M1 (Polynomial.X ^ (m + 2) - Polynomial.X) s = 0 → ∀ L, IsLab f last h c v m s L ↔ L = lab s) ∧
      Set.BijOn lab {s | Apsi last M0 M1 (Polynomial.X ^ (m + 2) - Polynomial.X) s = 0} (NC c (m + 1)) ∧
      ∀ s, Apsi last M0 M1 (Polynomial.X ^ (m + 2) - Polynomial.X) s = 0 →
        lab (wsc d (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h))) s) = rotG c (lab s)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem proposition_tuples_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (k : ℕ) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) :
    ∃ lab' : (Fin n → ℂ) → Fin (k + 1) → W, Set.BijOn lab' {s | Apsi last M0 M1 (Polynomial.X ^ (k + 1) - 1) s = 0} (NC c k) ∧
      ∀ s, Apsi last M0 M1 (Polynomial.X ^ (k + 1) - 1) s = 0 →
        lab' (wsc d (Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) * h))) s) = rotH c (lab' s)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {m : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y}
theorem isLab_iff (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov (Sig (m + 1)) p) (hj : IsEnd p j) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i)) (s : Fin n → ℂ) (V : Fin (m + 2) → W) :
    IsLab f last h c v m s V ↔ RtsIn W f last (Sig (m + 1)) s ∧ ∃ ρ : deck p →* W, IsRho f last h v p j s ρ ∧ labR c m ν ρ = V
```

Differences and notes:

- Reader, statement against the print: SAME. In part (1) the label is defined by cuts in the `w`-plane, and in the print by `ρ_s`; `isLab_iff` says that the two agree, so it belongs to part (1). In it, `p` is a universal covering of the plane without the points `Sig (m + 1)`, `j` is the component at infinity, and `ρ` is `ρ_s`.
- One Lean theorem for each of the two parts.

## Corollary 11.3

Printed text:

> For $p \in W$ we have $p \le_{\ell} c$ if and only if $p \le_{\mathrm{cd}} c$. For two elements $p$ and $q$ with $p \le_{\ell} c$ and $q \le_{\ell} c$ we have $p \le_{\ell} q$ if and only if $p \le_{\mathrm{cd}} q$.

Status: proved. Lean: `StrongParking.NewInterval.intervals` (file `Remarks/IntervalOrdersAndRoots.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}
theorem intervals (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) :
    (∀ p : W, absLe p c ↔ (1 - mat p).rank + (1 - mat (p⁻¹ * c)).rank = (1 - mat c).rank) ∧
    ∀ p q : W, absLe p c → absLe q c → (absLe p q ↔ (1 - mat p).rank + (1 - mat (p⁻¹ * q)).rank = (1 - mat q).rank)
```

Differences and notes:

- Reader: `intervals` SAME, both sentences.
- `absLe` is the order for the length `ℓ`. The other order is written out with the ranks.
- The eigenvalue of `c` is any primitive root of unity of order `h`.

## Theorem 11.4

Printed text:

> Let $\omega$ be a primitive root of unity of order $kh$. Every element of $\mathrm{NC}^{(k)}$ has a type. For a flat $X$ and $j \in \mathbb Z$ the number of elements of $\mathrm{NC}^{(k)}$ of type $X$ that $g^j$ fixes is
>
> $$\frac1{|\Gamma_X|} \sum_{\nu \in \Gamma_X} \chi_X\bigl(\ker(\nu - \omega^{-j}),\, kh+1\bigr) ,$$
>
> where the kernel is taken in $X$. In particular the number of elements of type $X$ is $\chi_X(X, kh+1)/|\Gamma_X|$.

Status: proved. Lean: `StrongParking.types`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem types [Finite W] (hW : IsCRG W) {h : ℕ} {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = ρ • v) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) :
    (∀ v, gen c m v ∈ NC c (m + 1) ↔ v ∈ NC c (m + 1)) ∧
    (∀ v ∈ NC c (m + 1), ∃ X, IsFlat W X ∧ HasType v X) ∧
    (∀ X, IsFlat W X → ∀ j : ℤ,
      (Set.ncard {v | v ∈ NC c (m + 1) ∧ HasType v X ∧ (gen c m ^ j) v = v} : ℚ) =
        1 / Fintype.card (Gam W X) * ∑ ν : Gam W X, (((chi W X (eigIn W X ν (ω ^ (-j)))).eval (((m + 1) * h + 1 : ℕ) : ℤ) : ℤ) : ℚ)) ∧
    ∀ X, IsFlat W X →
      (Set.ncard {v | v ∈ NC c (m + 1) ∧ HasType v X} : ℚ) = (((chi W X X).eval (((m + 1) * h + 1 : ℕ) : ℤ) : ℤ) : ℚ) / Fintype.card (Gam W X)
```

Differences and notes:

- Reader, statement against the print: SAME.
- `ω` is any primitive root of unity of order `k h`, as in the print.

## Example 11.5

Printed text:

> Let $W = S_3$, $h = 3$, $k = 1$. So $kh+1 = 4$. The numbers of type $V$, of the type of a mirror and of type $0$ are $(4-1)(4-2)/6 = 1$, $4 - 1 = 3$ and $1$. Let $j = 1$. We evaluate the sum of the last theorem for each type. For $X = V$ only the two elements $\nu$ of order $3$ contribute to the sum over the group. Each of them contributes $4 - 1$, and after the division by the order of the group we get $6/6 = 1$. For a mirror $X$ the group $\Gamma_X$ is trivial, and $\ker(1 - \omega^{-1}) = 0$ is contained in the other mirrors, so the number is $0$. For $X = 0$ it is $1$, so conjugation by $c$ fixes two of the five noncrossing partitions, $1$ and $c$. This agrees with $\mathrm{Cat}^{(1)}(e^{2\pi i/3}) = (3+3)/3 = 2$.

Status: proved. Lean: `StrongParking.ExampleS3.example_types`. File: `ExampleS3Types.lean`.

Formal text:

```lean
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
      P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / 3)) = (3 + 3) / 3 ∧ ((3 + 3) / 3 : ℂ) = 2
```

Differences and notes:

- The statement is for `c = diag(ζ^(-1), ζ)`, the element `c` of Example 6.7. The conjugate element `c^(-1)` has no separate statement.
- "Contribute" is stated as: the summand of each other `ν` is 0. The numbers for a mirror are stated for each mirror.
- The form `1 + q^2 + q^3 + q^4 + q^6` of `Cat^(1)(q)` is not in print. It is added, with the proof that it is the only polynomial with the property that defines `Cat^(1)(q)`.

## Remark 11.6 (Orbits of subgroups)

Printed text:

> For a subgroup $K$ of $W$ and a primitive root of unity $\omega$ of order $kh$, $k \ge 1$, the number of $K$-orbits in $\mathrm{Park}_c(k)$ that $g^j$ maps to themselves is $\mathcal P_K(\omega^j)$ with
>
> $$\mathcal P_K(q) \coloneqq \frac1{|K|} \sum_{w \in K} \frac{\det(1 - q^{kh+1}w)}{\det(1 - qw)} ;$$
>
> if $c$ has a regular eigenvector of eigenvalue $\omega^{-k}$, this follows from Theorem 3.1(3) by the argument of [Armstrong, Reiner and Rhoades 2015, Section 3.2] and [Rhoades 2014, Theorem 3.7]. The general case reduces to this one, because the value does not depend on the choice of the primitive root of unity. We show this now. Let $\theta_1, \ldots, \theta_n$ be the coordinates of a system of degree $kh+1$. The summand of $w$ is the graded trace of $w^{-1}$ on $\mathbb C[V]/(\theta_1, \ldots, \theta_n)$, and this space has finite dimension, so $\mathcal P_K$ is a polynomial. For $u$ prime to $|W|$ the map $w \mapsto w^u$ is a bijection of $K$. Hence the coefficients of $\mathcal P_K$ are rational, and the integer $\mathcal P_K(\omega^j)$ is the same for every primitive $\omega$. For $K = W$ we have $\mathcal P_W(q) = \mathrm{Cat}^{(k)}(q)$ by a formula of Solomon [Solomon 1963, (5)], and this gives another proof of Theorem 11.1(3).

Status: proved. Lean: `StrongParking.Remark115.remark_11_5`, `StrongParking.Remark115.remark_11_5_finite`, `StrongParking.Solomon.remark_11_6_top`, `StrongParking.Solomon.solomon_formula` (files `Remarks/S11_5.lean`, `Remarks/S11_5b.lean` and `Remarks/SolomonFormula.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem remark_11_5 [Fintype W] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) {c : W} (hc : Printed.HasReg W ζ⁻¹ c) (m : ℕ)
    (K : Subgroup W) [Fintype K] :
    (∀ (T : Fin n → MvPolynomial (Fin n) ℂ) (hT : IsSys W ((m + 1) * h + 1) T) (w : W),
      algebraMap ℂ[X] (RatFunc ℂ) (dt w ((m + 1) * h + 1)) / algebraMap ℂ[X] (RatFunc ℂ) (dt w 1) = algebraMap ℂ[X] (RatFunc ℂ) (trPoly hT w)) ∧
    (∃ P : ℕ[X], algebraMap ℂ[X] (RatFunc ℂ) (P.map (Nat.castRingHom ℂ)) = PK K ((m + 1) * h + 1) ∧
      ∀ (ω : ℂ), IsPrimitiveRoot ω ((m + 1) * h) → ∀ j : ℕ, ((Kept K c m j).ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j)) ∧
    ∀ u : ℕ, u.Coprime (Nat.card W) → Set.BijOn (fun w : W => w ^ u) K K
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {D : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ}
theorem remark_11_5_finite [Finite W] {h k : ℕ} (hT : IsSys W (k * h + 1) T) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) ∧
    (∀ e, n * (k * h) < e → piece (Ideal.span (Set.range T)) e = ⊥) ∧
    DirectSum.IsInternal (fun e : Fin (n * (k * h) + 1) => piece (Ideal.span (Set.range T)) e) ∧
    ∀ w : W, (∀ e : ℕ, gtr (sub_graded (mat w)) (Ideal.span (Set.range T)) (stable hT w) e = (trPoly hT w).coeff e) ∧
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (trPoly hT w) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (dt w (k * h + 1)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) (dt w 1)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
def SolomonFormula (W : Subgroup (GL (Fin n) ℂ)) [Fintype W] (d : Fin n → ℕ) : Prop :=
  ∀ t : RatFunc ℂ, 1 / (Nat.card W : RatFunc ℂ) * ∑ w : W, det (1 + t • (mat w).map (algebraMap ℂ (RatFunc ℂ))) / det (1 - (RatFunc.X : RatFunc ℂ) • (mat w).map (algebraMap ℂ (RatFunc ℂ))) =
    ∏ i, (1 + t * RatFunc.X ^ (d i - 1)) / (1 - RatFunc.X ^ d i)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem remark_11_5_solomon [Fintype W] [Fintype (⊤ : Subgroup W)] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) (solomon1963_formula5 : SolomonFormula W d)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) {c : W} (hc : Printed.HasReg W ζ⁻¹ c) (m : ℕ) :
    ∃ P : ℕ[X], algebraMap ℂ[X] (RatFunc ℂ) (P.map (Nat.castRingHom ℂ)) = PK (⊤ : Subgroup W) ((m + 1) * h + 1) ∧ ComplexParking.Sieve.IsCat d h (m + 1) P ∧
      ∀ (ω : ℂ), IsPrimitiveRoot ω ((m + 1) * h) → ∀ j : ℕ,
        ({v | v ∈ ComplexParking.Sieve.NC c (m + 1) ∧ (ComplexParking.Sieve.rotG c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j)
```

Differences and notes:

- Reader: `remark_11_5` WEAKER, missing "this space has finite dimension"; `remark_11_5_finite` gives this part and is STRONGER than its own sentence; `remark_11_5_solomon` SAME for its clause, with the formula of Solomon as a hypothesis. `solomon_formula` proves this hypothesis for the groups with (D), and `remark_11_6_top` is `remark_11_5_solomon` without it; a separate reader compared `remark_11_6_top` with the print, and `solomon_formula` with the formula as we wrote it out: MATCH ([`READERS.md`](READERS.md), Section 6). The three together, compared with the whole printed remark: STRONGER; every sentence is there, and the coefficients of `𝒫_K` are natural numbers.
- `PK K D` is `𝒫_K(q)`, `dt w e` is `det(1 - q^e w)`, `trPoly hT w` is the graded trace of `w⁻¹`, `piece I e` is the part of degree `e` of `ℂ[V]/I`, and `Kept K c m j` is the set of the `K`-orbits that `g^j` maps to themselves (`k = m + 1`).
- The coefficients of `𝒫_K` are natural numbers here; the print says rational. The bijection `w ↦ w^u` is stated, but the proof does not use it.
- The count holds for every primitive `ω` of order `kh` at once. The exponent `j` is a natural number; `g` has finite order on `Park_c(k)`, so the negative `j` give nothing new.

## Proposition 11.7

Printed text:

> Let $R = \mathbb C[y_1, \ldots, y_n]$ be graded by positive integral weights $b_1, \ldots, b_n$, and let $F_1, \ldots, F_n \in R$ be homogeneous of weights $D_1, \ldots, D_n \ge 1$ with the only common zero $0$. Then there are monomials $u_1, \ldots, u_N$ whose classes are a basis of $R/(F_1, \ldots, F_n)$ and that have the following property. For every $i$ let $Q_i \in R$ be such that $Q_i - F_i$ has only terms of weight less than $D_i$, and let $Q_1, \ldots, Q_n$ have $\prod_i D_i/\prod_i b_i$ distinct common zeros. Let $\lambda \in \mathbb C$ be such that $\lambda^e = \lambda^{D_i}$ for the weight $e$ of every monomial of $Q_i$, for all $i$. Then exactly $\sum_{j=1}^N \lambda^{e_j}$ of the common zeros $y$ satisfy $(\lambda^{b_1}y_1, \ldots, \lambda^{b_n}y_n) = y$, where $e_j$ is the weight of $u_j$.

Status: proved. Lean: `StrongParking.NewFiltered.deformations`, `StrongParking.GapFiltered.deformations_all` (file `Remarks/FilteredDeformations.lean`).

Formal text:

```lean
variable {n : ℕ}
theorem deformations {d D : Fin n → ℕ} (hb : ∀ i, 1 ≤ d i) (hD : ∀ l, 1 ≤ D l) (T : Fin n → MvPolynomial (Fin n) ℂ) (hT : ∀ l, ∀ m ∈ (T l).support, wt d m = D l)
    (h0 : ∀ z : Fin n → ℂ, (∀ l, eval z (T l) = 0) → z = 0) :
    ∃ (N : ℕ) (u : Fin N → Fin n →₀ ℕ),
      LinearIndependent ℂ (fun x => qm (Ideal.span (Set.range T)) (monomial (u x) (1 : ℂ))) ∧ Submodule.span ℂ (Set.range fun x => qm (Ideal.span (Set.range T)) (monomial (u x) (1 : ℂ))) = ⊤ ∧
      ∀ Q : Fin n → MvPolynomial (Fin n) ℂ, (∀ l, ∀ m ∈ (T l - Q l).support, wt d m < D l) → {z | ∀ l, eval z (Q l) = 0}.ncard * ∏ i, d i = ∏ l, D l →
        ∀ ω : ℂ, (∀ l, ∀ m ∈ (Q l).support, ω ^ wt d m = ω ^ D l) →
          ({z | (∀ l, eval z (Q l) = 0) ∧ ∀ i, ω ^ d i * z i = z i}.ncard : ℂ) = ∑ x, ω ^ wt d (u x)
```

Formal text (`Remarks/FilteredDeformationsNumber.lean`):

```lean
variable {n : ℕ}
theorem deformations_all {d D : Fin n → ℕ} (hb : ∀ i, 1 ≤ d i) (hD : ∀ l, 1 ≤ D l) (T : Fin n → MvPolynomial (Fin n) ℂ) (hT : ∀ l, ∀ m ∈ (T l).support, wt d m = D l)
    (h0 : ∀ z : Fin n → ℂ, (∀ l, eval z (T l) = 0) → z = 0) :
    ∃ (N : ℕ) (u : Fin N → Fin n →₀ ℕ), N * ∏ i, d i = ∏ l, D l ∧
      LinearIndependent ℂ (fun x => qm (Ideal.span (Set.range T)) (monomial (u x) (1 : ℂ))) ∧ Submodule.span ℂ (Set.range fun x => qm (Ideal.span (Set.range T)) (monomial (u x) (1 : ℂ))) = ⊤ ∧
      ∀ Q : Fin n → MvPolynomial (Fin n) ℂ, (∀ l, ∀ m ∈ (T l - Q l).support, wt d m < D l) → {z | ∀ l, eval z (Q l) = 0}.ncard = N →
        ∀ ω : ℂ, (∀ l, ∀ m ∈ (Q l).support, ω ^ wt d m = ω ^ D l) →
          (∀ z, (∀ l, eval z (Q l) = 0) → ∀ l, eval (fun i => ω ^ d i * z i) (Q l) = 0) ∧
          ({z | (∀ l, eval z (Q l) = 0) ∧ ∀ i, ω ^ d i * z i = z i}.ncard : ℂ) = ∑ x, ω ^ wt d (u x)
```

Differences and notes:

- Reader: `deformations` SAME: one list of monomials for all Q, and the same count.
- The weights `b_i` are `d i`, the `F_i` are `T i`, `λ` is `ω`, and `wt d m` is the weight of the monomial with the exponents `m`. The list `u` does not depend on `Q`.
- The hypothesis on the number of the zeros is written without a quotient: `|{Q = 0}| · ∏ d_i = ∏ D_i`. An infinite set counts as 0 in Lean, and this is excluded because the right side is not 0.
- The first proof of Theorem 11.1 (3) and (4) uses this proposition. It has its own entries (Section 11.4) in the last part of this file.
- Reader: `deformations_all` STRONGER. It adds that `N ∏ b_i = ∏ D_i` and that the scaling by `λ` preserves the set of the common zeros; the paper has both in the proof.

## Remark 11.8 (Narayana and Kirkman numbers)

Printed text:

> Let $k \ge 1$, and let $\mathrm{Nar}_i$ be the number of elements of $\mathrm{NC}^{(k)}$ with $\dim\operatorname{Fix}(v_0) = i$. By Theorem 11.4 it is the sum of the numbers $\chi_X(X, kh+1)/|\Gamma_X|$ over the $W$-orbits of flats $X$ of dimension $i$. The permutation module $\mathbb C[\mathrm{Park}_c(k)]$ is the sum, over the elements of $\mathrm{NC}^{(k)}$, of the modules induced from the trivial module of $W_X$, $X = \operatorname{Fix}(v_0)$. A reflection with the mirror $H$ has in $\wedge^iV$ the space $\wedge^iH$ of fixed vectors. The group $W_X$ is generated by reflections, $X$ is the intersection of their mirrors $H$, and the intersection of the spaces $\wedge^iH$ is $\wedge^iX$. So $(\wedge^iV)^{W_X} = \wedge^iX$. Therefore by Theorem 3.1(3)
>
> $$\begin{split} \sum_i \dim\operatorname{Hom}_W\bigl(\wedge^iV,\, \mathbb C[\mathrm{Park}_c(k)]\bigr)\,u^i &= \sum_i \mathrm{Nar}_i\,(1+u)^i \\ &= \frac1{|W|} \sum_{w \in W} \det(1+uw)\,(kh+1)^{\dim V^w} . \end{split}$$
>
> For real $W$ and $k = 1$ the first equation is [Armstrong, Reiner and Rhoades 2015, Corollary 3.3].

Status: proved. Lean: `StrongParking.Remark116.remark_11_6`, `StrongParking.Remark116.remark_11_6_flats`, `StrongParking.Remark116.remark_11_6_steps`, `StrongParking.Remark116.exists_reps`, `StrongParking.Remark116.parkEquiv`, `StrongParking.Remark116.parkEquiv_smul`, `StrongParking.Remark116.ext_fix_refl` (files `Remarks/S11_6.lean` and `Remarks/S11_6b.lean`), `StrongParking.Remark116.indTrivialEquiv`, `StrongParking.Remark116.parkModuleEquiv`, `StrongParking.Remark116.parkModule_iso` (file `Remarks/ParkInducedModules.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} [Fintype W]
theorem remark_11_6 (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (m : ℕ) :
    (∀ i R, IsReps W i R → (Nar c (m + 1) i : ℚ) = ∑ X ∈ R, (((chi W X X).eval (((m + 1) * h + 1 : ℕ) : ℤ) : ℤ) : ℚ) / Nat.card (Gam W X)) ∧
    (∀ v ∈ NC c (m + 1), IsFlat W (fixSp (v 0)) ∧ ∀ i, Representation.invariants ((ext W i).comp (ptStab W (fixSp (v 0))).subtype) =
      LinearMap.range (exteriorPower.map i (fixSp (v 0)).subtype)) ∧
    ∑ i ∈ Finset.range (n + 1), C (finrank ℂ (Representation.IntertwiningMap (ext W i) (Representation.ofMulAction ℂ W (LPark c (m + 1)))) : ℂ) * X ^ i =
      ∑ i ∈ Finset.range (n + 1), C (Nar c (m + 1) i : ℂ) * (1 + X) ^ i ∧
    ∑ i ∈ Finset.range (n + 1), C (finrank ℂ (Representation.IntertwiningMap (ext W i) (Representation.ofMulAction ℂ W (LPark c (m + 1)))) : ℂ) * X ^ i =
      C (1 / Fintype.card W : ℂ) * ∑ w : W, det (1 + (X : ℂ[X]) • (mat w).map C) * C ((((m + 1) * h + 1 : ℕ) : ℂ) ^ finrank ℂ (fixSp w))
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem remark_11_6_flats (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {X : Submodule ℂ (Fin n → ℂ)} (hX : IsFlat W X) :
    Subgroup.closure {r : W | IsRefl r ∧ r ∈ ptStab W X} = ptStab W X ∧
    X = ⨅ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W X}, fixSp r ∧
    ∀ i : ℕ,
      (∀ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W X}, ∀ x : ⋀[ℂ]^i (Fin n → ℂ), ext W i r x = x ↔ x ∈ LinearMap.range (exteriorPower.map i (fixSp r).subtype)) ∧
      ⨅ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W X}, LinearMap.range (exteriorPower.map i (fixSp r).subtype) = LinearMap.range (exteriorPower.map i X.subtype) ∧
      Representation.invariants ((ext W i).comp (ptStab W X).subtype) = LinearMap.range (exteriorPower.map i X.subtype)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem remark_11_6_steps (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (m : ℕ) {v : Fin (m + 2) → W} (hv : v ∈ NC c (m + 1)) :
    Subgroup.closure {r : W | IsRefl r ∧ r ∈ ptStab W (fixSp (v 0))} = ptStab W (fixSp (v 0)) ∧
    fixSp (v 0) = ⨅ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W (fixSp (v 0))}, fixSp r ∧
    ∀ i : ℕ, ⨅ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W (fixSp (v 0))}, LinearMap.range (exteriorPower.map i (fixSp r).subtype) =
      LinearMap.range (exteriorPower.map i (fixSp (v 0)).subtype)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem exists_reps [Finite W] (i : ℕ) : ∃ R, IsReps W i R
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
noncomputable def parkEquiv (c : W) (k : ℕ) : LPark c k ≃ Σ v : NC c k, W ⧸ ptStab W (fixSp (v.1 0))
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem parkEquiv_smul (c : W) (k : ℕ) (w : W) (a : LPark c k) : parkEquiv c k (w • a) = ⟨(parkEquiv c k a).1, w • (parkEquiv c k a).2⟩
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem ext_fix_refl [Finite W] {r : W} (hr : IsRefl r) (i : ℕ) (x : ⋀[ℂ]^i (Fin n → ℂ)) :
    ext W i r x = x ↔ x ∈ LinearMap.range (exteriorPower.map i (fixSp r).subtype)
```

Differences and notes:

- Reader: `remark_11_6` WEAKER, missing the two steps "`W_X` is generated by reflections" and "the intersection of the spaces `∧^i H` is `∧^i X`"; `remark_11_6_steps` has these steps and is SAME on them, and `remark_11_6_flats` is STRONGER on them (every flat `X`); `exists_reps`, `parkEquiv_smul` and `ext_fix_refl` SAME, each for its clause. The two files together, compared with the whole printed remark: both displayed equations and all steps are there, except that they have the permutation module as a sum of induced modules for the `W`-sets only; `parkModuleEquiv` below has it for the modules.
- `Nar c k i` is `Nar_i`, `fixSp w` is `Fix(w)`, `ptStab W X` is `W_X`, `Gam W X` is `Γ_X`, `ext W i` is the action on `∧^i V`, and `IsReps W i R` says that `R` has one flat from each `W`-orbit of the flats of dimension `i`.
- The permutation module as a sum of induced modules: `parkEquiv` and `parkEquiv_smul` have it for the sets, that is, `Park_c(k)` is the disjoint union of the `W`-sets `W/W_X`. `parkModuleEquiv` and `parkModule_iso` (file `Remarks/ParkInducedModules.lean`) have the printed sentence for the modules: an isomorphism of the representations of `W`, as data and as an existence statement. Reader: SAME for each of the two; they hold for every subgroup `W` of `GL_n(ℂ)` and every `c`. `indTrivialEquiv` is a step: the module induced from the trivial module of `H` is `k[G/H]`. Reader: WEAKER than the sentence, because `Park_c(k)` is not in it.

```lean
variable (k : Type) [CommRing k] {G : Type} [Group G] (H : Subgroup G)
noncomputable def indTrivialEquiv :
    Representation.Equiv (Representation.ind H.subtype (Representation.trivial k H k))
      (Representation.ofMulAction k G (G ⧸ H))
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
abbrev parkStab {c : W} {k : ℕ} (v : NC c k) : Subgroup W := ptStab W (fixSp (v.1 0))
noncomputable abbrev parkInd {c : W} {k : ℕ} (v : NC c k) :=
  Representation.ind (parkStab v).subtype (Representation.trivial ℂ (parkStab v) ℂ)
noncomputable def parkModuleEquiv (c : W) (k : ℕ) :
    Representation.Equiv (Representation.ofMulAction ℂ W (LPark c k))
      (Representation.directSum fun v : NC c k => parkInd v)
theorem parkModule_iso (c : W) (k : ℕ) :
    Nonempty (Representation.Equiv (Representation.ofMulAction ℂ W (LPark c k))
      (Representation.directSum fun v : NC c k => parkInd v))
```

- `∧^i H` and `∧^i X` are the images in `∧^i V`. The credit for real `W` and `k = 1` is not stated.

## Theorem 12.1

Printed text:

> The following two statements are equivalent.
>
> **(1)** For every system $T$ of $(W,k)$ there is a bijection $V^T \to \mathrm{Park}_c(k)$ that commutes with $W$ and carries multiplication by $\omega$ to $g$.
>
> **(2)** Every system of $(W,k)$ is reduced.
>
> They hold if and only if $n = 1$, or $n = 2$ and $k = 1$, or $n = 2$, $k = 2$ and $h$ is odd.

Status: proved. Lean: `StrongParking.strong_range`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
theorem strong_range {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → IsoR c m T) ↔ ∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ∧
    ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → IsoR c m T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c)))
```

Differences and notes:

- Reader, statement against the print: SAME.
- No difference in content.

## Proposition 12.2

Printed text:

> If $n = 1$, every system is reduced. If $n = 2$, every system is reduced if and only if $k = 1$, or $k = 2$ and $h$ is odd.

Status: proved. Lean: `StrongParking.strong_ranktwo`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
theorem strong_ranktwo {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (n = 1 → ∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ∧
    (n = 2 → ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ↔ m + 1 = 1 ∨ (m + 1 = 2 ∧ Odd (orderOf c))))
```

Differences and notes:

- No difference in content.
- Second proof: `ShortProofs.S12_2.strong_ranktwo_short` in `ShortProofs/S12_2.lean`, with the same statement. It follows the printed proof.

## Corollary 12.3

Printed text:

> Let $n = 2$ and $h \ge 3$, and let $k \ge 3$, or $k = 2$ and $h$ even. Let $\delta \in \{0,1\}$ be the parity of $(k-1)h$. The system $T$ at the end of the last proof has exactly
>
> $$1 + kh\,\bigl(2 + (1+\delta)h\bigr)$$
>
> fixed points.

Status: proved. Lean: `StrongParking.NewRankTwo.rank_two` (file `Remarks/RankTwoFixedPoints.lean`).

Formal text:

```lean
noncomputable def T1 (h N e δ : ℕ) (x y : ℂ) : ℂ := 2 * (x ^ N + y ^ N) * x + (x * y) ^ e * (x ^ h + y ^ h) ^ δ * y ^ (h - 1)
noncomputable def T2 (h N e δ : ℕ) (x y : ℂ) : ℂ := 2 * (x ^ N + y ^ N) * y + (x * y) ^ e * (x ^ h + y ^ h) ^ δ * x ^ (h - 1)
theorem rank_two {h k : ℕ} (hh : 3 ≤ h) (hk : 3 ≤ k ∨ (k = 2 ∧ Even h)) : ∃ e δ : ℕ, δ = (k - 1) * h % 2 ∧ 2 * e = 2 + (k - 1 - δ) * h ∧
    (∃ P : Fin 2 → MvPolynomial (Fin 2) ℂ, (∀ i, (P i).IsHomogeneous (k * h + 1)) ∧ ∀ z, eval z (P 0) = T1 h (k * h) e δ (z 0) (z 1) ∧ eval z (P 1) = T2 h (k * h) e δ (z 0) (z 1)) ∧
    (∀ ζ : ℂ, ζ ^ h = 1 → ∀ x y, T1 h (k * h) e δ (ζ * x) (ζ⁻¹ * y) = ζ * T1 h (k * h) e δ x y ∧ T2 h (k * h) e δ (ζ * x) (ζ⁻¹ * y) = ζ⁻¹ * T2 h (k * h) e δ x y) ∧
    (∀ x y, T1 h (k * h) e δ y x = T2 h (k * h) e δ x y) ∧
    (∀ x y, T1 h (k * h) e δ x y = 0 → T2 h (k * h) e δ x y = 0 → x = 0 ∧ y = 0) ∧
    Set.ncard {z : ℂ × ℂ | T1 h (k * h) e δ z.1 z.2 = z.1 ∧ T2 h (k * h) e δ z.1 z.2 = z.2} = 1 + k * h * (h + 2 + δ * h)
```

Differences and notes:

- Reader: `rank_two` SAME: the same map, the same h and k, the same number. For h = k = 3 the number is 46. The dihedral group appears only through its generators.
- `N` is `kh`, `δ` is the parity of `(k-1)h`, and `2e = 2 + (k-1-δ)h`. The number is written as `1 + kh(h + 2 + δh)`.
- The case `h = k = 3` is the text after the corollary: `e = 4`, `δ = 0`, and `1 + 9 · 5 = 46`.

## Remark 12.4

Printed text:

> By Proposition 12.2 the entry "Strong" for the type $A_2$ and all $k \ge 1$ in [Rhoades 2017, Table 1] holds for $k \le 2$ only. The strong form for the type $A_3$ and $k = 1$, which is announced in [Armstrong, Reiner and Rhoades 2015, footnote 9], is excluded by Example 2.1.

Status: proved. Lean: `StrongParking.Remark123.type_A2`, `StrongParking.Remark123.type_A3` (file `Remarks/S12_3.lean`).

Formal text:

```lean
theorem type_A2 {W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    (h3 : orderOf c = 3) (m : ℕ) : (∀ T, IsSys W ((m + 1) * 3 + 1) T → IsoR c m T) ↔ m + 1 ≤ 2
```

Formal text:

```lean
theorem type_A3 {c : W4} (hc : NCCount.IsCoxeterElt W4 c) :
    orderOf c = 4 ∧ IsSys W4 (1 * orderOf c + 1) Tex ∧ (C86.RPark W4 c 1).ncard = 125 ∧ (VT Tex).ncard < 125 ∧
    (¬ ∃ Φ : (Fin 3 → ℂ) → Set W4 × (Fin 2 → W4), Set.BijOn Φ (VT Tex) (C86.RPark W4 c 1)) ∧ ¬ ∀ T, IsSys W4 (1 * orderOf c + 1) T → IsoR c 0 T
```

Differences and notes:

- Reader: SAME for both.
- `IsoR c m T` is the bijection of the strong form for the system `T`, `k = m + 1`. The type `A_2` is a real reflection group of rank 2 with `h = 3`.
- What the two cited papers print is not stated. The theorems give the mathematical part. For `A_3` there is no bijection at all between `V^T` and `Park_c(1)`.

## Proposition 12.5

Printed text:

> Let $k \ge 2$ and $2 \le m \le n$, and let $k$ not divide $m$. Then
>
> $$\tag{12.1}
> T \coloneqq k\,\sigma\,\Theta_{k-1} - m(k-1)\,\Theta_k$$
>
> is a system of degree $kh+1$, and it is not reduced.

Status: proved. Lean: `StrongParking.printed_system`, `StrongParking.fuss_notRed`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ}
theorem printed_system (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmn : m ≤ n) (hkm : ¬ k ∣ m) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ x, (fun s => eval x (T s)) = ((k : ℂ) * (Rm last M0 M1 (Pm f x)).sum) • Theta f θ last h M0 M1 (k - 1) x
        - ((m : ℂ) * ((k : ℂ) - 1)) • Theta f θ last h M0 M1 k x) ∧
      IsSys W (k * h + 1) T ∧ ¬ IsRed T
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ}
theorem fuss_notRed (hW : IsFinIrr W) (hD : IsDuality W h) {k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hkn : 3 ≤ k ∨ 3 ≤ n) : NotRed W (k * h + 1)
```

Differences and notes:

- `printed_system` is the proposition, for the printed map `T` with its signs. `Rm .. (Pm f x)` is the multiset of the roots of `π(x)`, so its sum is `σ(x)`. `Theta .. j` is `Θ_j` for each `j ≥ 0`. The theorem says that `T` is given by polynomials.
- `Setting` holds the standing data of Section 4 with the condition (D): basic invariants, basic fields, the degrees in increasing order. `IsPencil` says that `M0` and `M1` are the matrices of (4.2). `IsSys` is "system" and `IsRed` is "reduced".
- `fuss_notRed` is the sentence after the proposition: a system that is not reduced exists for `k ≥ 3`, `n ≥ 2` and for `k = 2`, `n ≥ 3`.
- The proof of `printed_system` in `Library/` is not the printed one: it uses the map `(-1)^k T` and one substitution `x ↦ l x` with `l^h = -1`.
- Second proof: `ShortProofs.S12_4.printed_system_short`, `ShortProofs.S12_4.fuss_notRed_short` in `ShortProofs/S12_4.lean`, with the same statements. They follow the printed proof.

## Proposition 12.6

Printed text:

> Let $n = 2$. Every system of degree $kh+1$ is reduced if and only if $k = 1$, or $k = 2$ and $d_1$ does not divide $h$.

Status: proved. Lean: `StrongParking.rank_two`, `StrongParking.Gm12`, `StrongParking.degrees_four_six`.

Formal text:

```lean
theorem rank_two {W : Subgroup (GL (Fin 2) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin 2 → ℕ} (hd : IsDegrees W d) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps W (k * h + 1), IsSystem W (k * h + 1) T.1 → T ∈ RedSys W (k * h + 1)) ↔ k = 1 ∨ k = 2 ∧ ¬ min (d 0) (d 1) ∣ h
```

Formal text:

```lean
theorem Gm12 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps (ComplexParking.Fam.G m) (k * (2 * m) + 1), IsSystem (ComplexParking.Fam.G m) (k * (2 * m) + 1) T.1 → T ∈ RedSys (ComplexParking.Fam.G m) (k * (2 * m) + 1)) ↔ k = 1
```

Formal text:

```lean
theorem degrees_four_six {W : Subgroup (GL (Fin 2) ℂ)} (hW : IsCRG W) (hD : IsDuality W 6) (hd : IsDegrees W ![4, 6]) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps W (k * 6 + 1), IsSystem W (k * 6 + 1) T.1 → T ∈ RedSys W (k * 6 + 1)) ↔ k ≤ 2
```

Differences and notes:

- `min (d 0) (d 1)` is `d_1` of the paper.
- `Gm12` and `degrees_four_six` are cases from the text after the proposition: the groups `G(d,1,2)`, and every group with the degrees 4 and 6. The whole list is `rank_two_list` below.
- Second proof: `ShortProofs.S12_5.rank_two_short`, `ShortProofs.S12_5.Gm12_short`, `ShortProofs.S12_5.degrees_four_six_short` in `ShortProofs/S12_5.lean`, with the same statements. They follow the printed proof.

Printed text after the proof:

> So for $n = 2$ the answer depends only on the degrees. For $k \ge 3$ there is always a nonreduced system.
>
> For $k = 2$ every system is reduced for the dihedral groups with $h$ odd and for the following groups, with their degrees in [Shephard and Todd 1954, Table VII]: $G_4$ with $(4,6)$, $G_8$ with $(8,12)$, $G_{16}$ with $(20,30)$ and $G_{20}$ with $(12,30)$.
>
> For the dihedral groups with $h$ even and for the following groups every system is reduced for $k = 1$ only: $G(d,1,2)$ for $d \ge 2$ with $(d,2d)$, $G_5$ with $(6,12)$, $G_6$ with $(4,12)$, $G_9$ with $(8,24)$, $G_{10}$ with $(12,24)$, $G_{14}$ with $(6,24)$, $G_{17}$ with $(20,60)$, $G_{18}$ with $(30,60)$ and $G_{21}$ with $(12,60)$.

Status of this text: proved. Lean: `StrongParking.Remarks.rank_two_list`, `StrongParking.Remarks.table`, `StrongParking.Remarks.rank_two_orders` (file `Remarks/RankTwoList.lean`; the groups are in `Remarks/RankTwoGroups.lean`).

Formal text:

```lean
def AllReduced {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) : Prop := ∀ T : EqMaps W D, IsSystem W D T.1 → T ∈ RedSys W D
```

Formal text:

```lean
def listTwo : List (ℕ × ℕ × ℕ) := [(4, 4, 6), (8, 8, 12), (16, 20, 30), (20, 12, 30)]
```

Formal text:

```lean
def listOne : List (ℕ × ℕ × ℕ) := [(5, 6, 12), (6, 4, 12), (9, 8, 24), (10, 12, 24), (14, 6, 24), (17, 20, 60), (18, 30, 60), (21, 12, 60)]
```

Formal text:

```lean
def ShephardToddTable (G : ℕ → Subgroup (GL (Fin 2) ℂ)) : Prop :=
  ∀ r ∈ listTwo ++ listOne, IsCRG (G r.1) ∧ IsDuality (G r.1) r.2.2 ∧ IsDegrees (G r.1) ![r.2.1, r.2.2]
```

Formal text:

```lean
noncomputable def GST : ℕ → Subgroup (GL (Fin 2) ℂ)
  | 4 => grp D4 (R4 * D4 * R4)
  | 5 => grp D4 E4
  | 6 => grp D4 R4
  | 8 => grp D6 (R6 * D6 * R6)
  | 9 => grp D6 R6
  | 10 => grp D6 E6
  | 14 => grp E6 R6
  | 16 => grp D12 (R12 * D12 * R12)
  | 17 => grp D12 R12
  | 18 => grp D12 E12
  | 20 => grp E12 (R12 * E12 * R12)
  | 21 => grp E12 R12
  | _ => ⊥
```

Formal text:

```lean
theorem table : ShephardToddTable GST
```

Formal text:

```lean
theorem rank_two_list :
    -- the answer depends only on the degrees
    (∀ (W W' : Subgroup (GL (Fin 2) ℂ)) (h : ℕ) (d : Fin 2 → ℕ), IsCRG W → IsCRG W' → IsDuality W h → IsDuality W' h → IsDegrees W d → IsDegrees W' d →
      ∀ k, 1 ≤ k → (AllReduced W (k * h + 1) ↔ AllReduced W' (k * h + 1))) ∧
    -- for `k ≥ 3` there is always a system that is not reduced
    (∀ (W : Subgroup (GL (Fin 2) ℂ)) (h : ℕ), IsCRG W → IsDuality W h → ∀ k, 3 ≤ k → ∃ T : EqMaps W (k * h + 1), IsSystem W (k * h + 1) T.1 ∧ T ∉ RedSys W (k * h + 1)) ∧
    -- the exceptional groups: the table and the answer
    (ShephardToddTable RankTwoGroups.GST ∧
      (∀ r ∈ listTwo, ∀ k, 1 ≤ k → (AllReduced (RankTwoGroups.GST r.1) (k * r.2.2 + 1) ↔ k ≤ 2)) ∧
      ∀ r ∈ listOne, ∀ k, 1 ≤ k → (AllReduced (RankTwoGroups.GST r.1) (k * r.2.2 + 1) ↔ k = 1)) ∧
    -- `G(d,1,2)`, `h = 2d`
    (∀ d, 2 ≤ d → IsDegrees (ComplexParking.Fam.G d) ![d, 2 * d] ∧ ∀ k, 1 ≤ k → (AllReduced (ComplexParking.Fam.G d) (k * (2 * d) + 1) ↔ k = 1)) ∧
    -- the dihedral groups, `k = m + 1`
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c → ∀ m : ℕ,
      (Odd (orderOf c) → ((∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → PaperP.Reduced T) ↔ m + 1 ≤ 2)) ∧
      (Even (orderOf c) → ((∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → PaperP.Reduced T) ↔ m + 1 = 1))
```

Formal text:

```lean
theorem rank_two_orders : ∀ r ∈ listTwo ++ listOne, Nat.card (RankTwoGroups.GST r.1) = r.2.1 * r.2.2
```

Differences and notes:

- Reader: an earlier form, in which the table of the 12 exceptional groups was a hypothesis, was SAME. A separate reader compared the present form and `table` with the print, and `rank_two_orders` with a description in words: MATCH ([`READERS.md`](READERS.md), Section 6).
- `GST i` is an explicit group with two generating reflections (`Remarks/RankTwoGroups.lean`). The table is proved: each `GST i` is a finite irreducible complex reflection group with the printed degrees, and it satisfies (D) with `h` the larger degree. No published theorem is a hypothesis.
- That `GST i` is the group with the number `i` in the table of 1954 is a statement on names and is not stated. By the first clause the answer depends only on the degrees.
- `rank_two_orders` (the orders of the 12 groups) is not printed.

## Example 12.7

Printed text:

> Let $n \ge 3$ and $k \ge 1$. Let $W = G(d,1,n)$ with $d \ge 2$ and $N = kn$, or $W = G(d,d,n)$ with $d \ge 2$ and $N = k(n-1)$. Then $kh = Nd$. Let $q = 2$, or $q = 3$ if $N = 2$. The map $T$ with the coordinates
>
> $$T_j(x) = x_j^{(N-1)d+1}\Bigl(N\sum_{i=1}^n x_i^d - q(N-1)x_j^d\Bigr)$$
>
> is a system of degree $kh+1$ that is not reduced. Indeed, $T$ is equivariant. Let $T(x) = 0$, and let $m$ of the coordinates be different from $0$. For these, $q(N-1)x_j^d = N\sum_i x_i^d$. If $m > 0$, then the sum over them gives $q(N-1) = mN$ (the sum $\sum_i x_i^d$ is not $0$, because some $x_j$ is not $0$). This is impossible, because $N$ does not divide $q$. Now let $qs^{Nd} = 1$. The point $x = s(1, \ldots, 1, 0, \ldots, 0)$ with $q$ coordinates $s$ is fixed, and $dT(x)$ has the eigenvalue $1$ on $u = (1,-1,0,\ldots,0)$: the derivative of $\sum_i x_i^d$ in the direction $u$ is $0$, and the first coordinate of $dT(x)u$ is $s^{Nd}\bigl(((N-1)d+1)q - dq(N-1)\bigr) = qs^{Nd} = 1$. For $d = 2$ these are the groups of the types $B_n$ and $D_n$. For $G(d,d,3)$ and $k = 1$ we have $N = 2$, $q = 3$ and $T_j = x_j^{d+1}(2\sum_i x_i^d - 3x_j^d)$.

Status: proved. Lean: `StrongParking.fam_notRed`, `StrongParking.famT_zero`, `StrongParking.famT_mult`, `StrongParking.Gd1n_notRed`, `StrongParking.Gddn_notRed`, `StrongParking.ExampleMonomial.example_monomial` (file `ExampleMonomialSystem.lean`), `StrongParking.ExampleMonomialPoint.explicit_point`, `StrongParking.ExampleMonomialPoint.exists_s`, `StrongParking.ExampleMonomialPoint.types_B_D` (file `ExampleMonomialPoint.lean`).

Formal text:

```lean
variable {n : ℕ}
theorem fam_notRed (d e : ℕ) [NeZero d] {M q : ℕ} (hM : 2 ≤ M) (hq : 2 ≤ q) (hqn : q ≤ n) (hMq : ¬ M ∣ q) : NotRed (Mon d e n) (M * d + 1)
```

Formal text:

```lean
variable {n : ℕ}
theorem famT_zero {d M q : ℕ} (hd : d ≠ 0) (hM : 2 ≤ M) (hq : ¬ M ∣ q) (x : Fin n → ℂ) (h : ∀ i, eval x (famT n d M q i) = 0) : x = 0
```

Formal text:

```lean
variable {n : ℕ}
theorem famT_mult {d M q : ℕ} (hd : d ≠ 0) (hM : 2 ≤ M) (hq : 2 ≤ q) (hqn : q ≤ n) :
    ∃ x ∈ VT (famT n d M q), ∃ u : Fin n → ℂ, u ≠ 0 ∧ (Matrix.of fun i j => eval x (pderiv j (famT n d M q i))) *ᵥ u = u
```

Formal text:

```lean
variable {n : ℕ}
theorem Gd1n_notRed (d n k : ℕ) [NeZero d] (hk : 1 ≤ k) (hn : 3 ≤ n ∨ n = 2 ∧ 2 ≤ k) : NotRed (Mon d d n) (k * (n * d) + 1)
```

Formal text:

```lean
variable {n : ℕ}
theorem Gddn_notRed (d n k : ℕ) [NeZero d] (hk : 1 ≤ k) (hn : 3 ≤ n ∨ n = 2 ∧ 3 ≤ k) : NotRed (Mon d 1 n) (k * ((n - 1) * d) + 1)
```

Formal text:

```lean
theorem example_monomial (n k d : ℕ) [NeZero d] (hn : 3 ≤ n) (hk : 1 ≤ k) (e h N q : ℕ) (hW : e = d ∧ h = n * d ∧ N = k * n ∨ e = 1 ∧ h = (n - 1) * d ∧ N = k * (n - 1))
    (hq : N ≠ 2 ∧ q = 2 ∨ N = 2 ∧ q = 3) :
    k * h = N * d ∧
    (∀ x j, eval x (famT n d N q j) = x j ^ ((N - 1) * d + 1) * ((N : ℂ) * ∑ i, x i ^ d - (q : ℂ) * ((N : ℂ) - 1) * x j ^ d)) ∧
    (∀ j, (famT n d N q j).IsHomogeneous (k * h + 1)) ∧
    (∀ (g : Mon d e n) (x : Fin n → ℂ), (fun j => eval (mat g *ᵥ x) (famT n d N q j)) = mat g *ᵥ fun j => eval x (famT n d N q j)) ∧
    (∀ x : Fin n → ℂ, (∀ j, eval x (famT n d N q j) = 0) → x = 0) ∧
    IsSystem (Mon d e n) (k * h + 1) (famT n d N q) ∧
    (∃ x ∈ VT (famT n d N q), ∃ u : Fin n → ℂ, u ≠ 0 ∧ (Matrix.of fun i j => eval x (pderiv j (famT n d N q i))) *ᵥ u = u) ∧
    ∀ T : EqMaps (Mon d e n) (k * h + 1), T.1 = famT n d N q → T ∉ RedSys (Mon d e n) (k * h + 1)
```

Differences and notes:

- `Mon d e n` is the group of the monomial matrices whose entries are `d`-th roots of 1 with a product whose `e`-th power is 1. So `Mon d d n` is `G(d,1,n)` and `Mon d 1 n` is `G(d,d,n)`.
- `famT n d M q` is the map `T` of the example, with `M` for the printed `N`. `fam_notRed` says that a system that is not reduced exists when `M ≥ 2`, `2 ≤ q ≤ n` and `M` does not divide `q`; the numbers `q` of the print satisfy this. `famT_zero` and `famT_mult` give the two properties for the map itself.
- `Gd1n_notRed` and `Gddn_notRed` are the two families. They hold for `d ≥ 1`, and also for `n = 2` with some `k`.
- `example_monomial` has all of the claim in one theorem: `kh = Nd`, the printed formula, the degree, the equivariance, the only zero, and that this map is not reduced. Reader: STRONGER (`d = 1` is allowed too). The explicit fixed point `s(1, .., 1, 0, .., 0)` and the vector `(1, -1, 0, .., 0)` are not named in it; it says that such a point and such a vector exist.
- `ExampleMonomialPoint.explicit_point` (file `ExampleMonomialPoint.lean`) has the printed point and the printed vector: the point is fixed, the derivative of `Σ x_i^d` in the direction `u` is 0, `dT(x)u = u`, and the first coordinate has the printed value 1. Reader: SAME, for every `q` with `2 ≤ q ≤ n`, every `d ≥ 1` and `N ≥ 1`. `exists_s`: there is an `s` with `q s^(Nd) = 1`. Reader: SAME.
- `types_B_D` (the same file) has the sentence on `d = 2`: `G(2,1,n)` is the group generated by the reflections in the roots `±e_i`, `±e_i ± e_j` of the type `B_n`, and `G(2,2,n)` is the group generated by the reflections in the roots `±e_i ± e_j` of the type `D_n`. Reader: SAME, for every `n`.

```lean
def pt (n q : ℕ) (s : ℂ) : Fin n → ℂ := fun i => if (i : ℕ) < q then s else 0
def vec (n : ℕ) : Fin n → ℂ := fun i => if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0
theorem explicit_point (n d N q : ℕ) (hd : d ≠ 0) (hN : 1 ≤ N) (hq : 2 ≤ q) (hqn : q ≤ n) (s : ℂ) (hs : (q : ℂ) * s ^ (N * d) = 1) :
    pt n q s ∈ VT (famT n d N q) ∧
    vec n ≠ 0 ∧
    de (pt n q s) (vec n) (∑ i, X i ^ d) = 0 ∧
    (Matrix.of fun i j => eval (pt n q s) (pderiv j (famT n d N q i))) *ᵥ vec n = vec n ∧
    ((Matrix.of fun i j => eval (pt n q s) (pderiv j (famT n d N q i))) *ᵥ vec n) ⟨0, by omega⟩
      = s ^ (N * d) * ((((N : ℂ) - 1) * d + 1) * q - d * q * ((N : ℂ) - 1)) ∧
    s ^ (N * d) * ((((N : ℂ) - 1) * d + 1) * q - d * q * ((N : ℂ) - 1)) = (q : ℂ) * s ^ (N * d) ∧
    (q : ℂ) * s ^ (N * d) = 1
theorem exists_s (d N q : ℕ) (hd : d ≠ 0) (hN : 1 ≤ N) (hq : q ≠ 0) : ∃ s : ℂ, (q : ℂ) * s ^ (N * d) = 1
noncomputable def refl (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v
def rootsD (n : ℕ) : Set (Fin n → ℂ) := {v | ∃ i j : Fin n, i ≠ j ∧ (v = Pi.single i 1 - Pi.single j 1 ∨ v = Pi.single i 1 + Pi.single j 1)}
def rootsB (n : ℕ) : Set (Fin n → ℂ) := {v | ∃ i : Fin n, v = Pi.single i 1} ∪ rootsD n
def refls (R : Set (Fin n → ℂ)) : Set (GL (Fin n) ℂ) := {g | ∃ v ∈ R, (g : Matrix (Fin n) (Fin n) ℂ) = refl v}
theorem types_B_D (n : ℕ) : Mon 2 2 n = Subgroup.closure (refls (rootsB n)) ∧ Mon 2 1 n = Subgroup.closure (refls (rootsD n))
```

- That `n d` and `(n-1) d` are the numbers `h` of these groups is not a part of these theorems. For `n = 3` it is in `remark_12_7_converse` (Remark 12.8).

## Remark 12.8

Printed text:

> Let $n = 3$, and let $W$ be not real. For $k \ge 2$ Proposition 12.5 gives a nonreduced system. For $k = 1$ there is one also. By the classification [Shephard and Todd 1954] and [Bessis 2015, Theorem 2.4] these groups are $G(d,1,3)$ and $G(d,d,3)$ with $d \ge 3$, for which we have Example 12.7, and $G_{24}$, $G_{25}$, $G_{26}$ and $G_{27}$. For the last four groups we give systems in Section B.7 and check them there by an exact computation. No theorem of this paper uses them. So for $n = 3$ there is a nonreduced system for every $W$ with (D) that is not real and every $k \ge 1$.

Printed text of Section B.7, on the four systems:

> This subsection belongs to Remark 12.8 and does not use the rest of the appendix. Here $W$ is complex and not real, $n = 3$ and $k = 1$. For each of the groups $G_{24}$, $G_{25}$, $G_{26}$ and $G_{27}$ we give a system that is not reduced.
>
> **(1)** $G_{25}$, $h = 12$, generated by the diagonal reflections of order $3$ and a reflection of order $3$ with the root $(1,1,1)$: $T_j = x_jA(x_j^3; x_k^3, x_l^3)$, $\{j,k,l\} = \{1,2,3\}$, with
>
> $$\begin{aligned} A(X;Y,Z) ={}& 171X^4 + 704X^3(Y+Z) + 1100X^2(Y^2+Z^2) + 41096X^2YZ \\ &{}+ 748X(Y^3+Z^3) + 38390XYZ(Y+Z) + 193(Y^4+Z^4) \\ &{}+ 374(Y^3Z+YZ^3) + 374Y^2Z^2 . \end{aligned}$$
>
> At a nonzero fixed point on the line of $(1,-1,0)$ the differential has the eigenvalue $1$ on the vector $(0,0,1)$.
>
> **(2)** $G_{26}$, $h = 18$, generated by $G_{25}$ and the permutations of the coordinates: $T_j$ as for $G_{25}$, with
>
> $$\begin{aligned} A(X;Y,Z) ={}& {-763}X^6 + 5134X^5(Y+Z) - 58378X^4(Y^2+Z^2) - 34952X^4YZ \\ &{}+ 289306X^3(Y^3+Z^3) + 1562266X^3YZ(Y+Z) \\ &{}- 119000X^2(Y^4+Z^4) + 1441702X^2YZ(Y^2+Z^2) \\ &{}+ 5419668X^2Y^2Z^2 + 14756X(Y^5+Z^5) + 7378XYZ(Y^3+Z^3) \\ &{}+ 1656242XY^2Z^2(Y+Z) - 763(Y^6+Z^6) \\ &{}+ 7378(Y^5Z + Y^4Z^2 + Y^3Z^3 + Y^2Z^4 + YZ^5) . \end{aligned}$$
>
> At a nonzero fixed point on the line of $(1,0,0)$ the differential has the eigenvalue $1$ on the plane $x_1 = 0$.
>
> **(3)** $G_{24}$, $h = 14$, generated by the reflections of order $2$ that fix $f_1 = x^4 + y^4 + z^4 + 3\alpha(x^2y^2 + y^2z^2 + z^2x^2)$ with $\alpha = \frac12(-1 + \sqrt{-7})$. We make equivariant maps from Hessian matrices, and for this we need some notation. Here $\operatorname{grad} F$ is the column of the partial derivatives. Let $H(F)$ be the Hessian matrix of $F$, and let $H(F,F')$ be the polarization of the adjugate matrix with $H(F,F) = 2\operatorname{adj}H(F)$. For invariants $F$, $F'$ and $F''$ the map $H(F,F')\operatorname{grad} F''$ is equivariant, because the group is generated by reflections with the determinant $-1$. We now apply this to the invariants of this group. Let $f_2$ be the multiple of $\det H(f_1)$ with leading coefficient $1$ in the lexicographic order $x > y > z$, let $\xi_2 = H(f_1,f_1)\operatorname{grad} f_2$ and $\xi_1 = H(f_1,f_2)\operatorname{grad} f_2$, and let $f_3$ be the multiple of $(\operatorname{grad} f_2)^{\mathsf T}\xi_2$ with leading coefficient $1$. The system is $T = f_1\xi_1 + \frac5{12}f_2\xi_2 + f_3\operatorname{id}$. At a nonzero fixed point on the line of $(1,0,0)$ the differential has the eigenvalue $1$ on the plane $x = 0$.
>
> **(4)** $G_{27}$, $h = 30$, generated by the reflections of order $2$ that fix $f_1 = 10x^3y^3 + 9(x^5+y^5)z - 45x^2y^2z^2 - 135xyz^4 + 27z^6$. We define $f_2$, $f_3$, $\xi_1$, $\xi_2$ in the same way as for $G_{24}$. The system is $T = f_1\xi_1 + \bigl(f_2 - \frac1{15}f_1^2\bigr)\xi_2 + (f_3 + f_1^5)\operatorname{id}$. At a nonzero fixed point on the line of $(0,0,1)$ the differential has the eigenvalue $1$ on the plane $z = 0$.
>
> [...]
>
> The eigenvalue in each item, and the equivariance for the first two groups, follow by substitution. The computation shows that $0$ is the only zero. For this let $D = h+1$ be the degree of $T$. If the products of $T_1$, $T_2$, $T_3$ with the monomials of degree $2D-2$ span all forms of degree $3D-2$, then $T$ has no nonzero zero. In the computation we first multiply $T$ by $36$ for $G_{24}$ and by $3$ for $G_{27}$. These numbers are common denominators of the coefficients, and the multiplication does not change the zeros of $T$. The matrix of the products then has full rank, that is, its rank is the number of monomials of degree $3D-2$. It has this rank already modulo the prime number $107$, so also in characteristic $0$. For $G_{24}$ this holds for both prime ideals of $\mathbb Z[\alpha]$ that contain $107$, that is, if we replace $\alpha$ by $48$ or by $58$, the two zeros of $X^2+X+2$ modulo $107$. The last column of the table gives the number $\lambda$ with $T(v) = \lambda v$ at the stated vector $v$, for $T$ as printed above, before this multiplication. \begin{center} \small \begin{tabular}{@{}lrrrr@{}} \toprule $W$ & $D$ & $3D-2$ & rank & $\lambda$ \\ \midrule $G_{25}$ & $13$ & $37$ & $741$ & $12$ \\ $G_{26}$ & $19$ & $55$ & $1596$ & $-763$ \\ $G_{24}$ & $15$ & $43$ & $990$ & $361 + 180\alpha$ \\ $G_{27}$ & $31$ & $91$ & $4278$ & $3907685673$ \\ \bottomrule \end{tabular} \end{center}

Status: proved, and the sentence that there are no other groups is proved relative to a cited hypothesis. Lean: `StrongParking.Statement.remark_12_8` (file `StatementCheck.lean`), `StrongParking.RankThree.rank_three` (file `RankThree/Statement.lean`), `StrongParking.RankThree.rank_three_notRed` (file `RankThree/NotReduced.lean`), `StrongParking.Remark127.remark_12_7_table`, `StrongParking.Remark127.remark_12_7_converse`, `StrongParking.Remark127.remark_12_7_systems`, `StrongParking.Remark127.rank_three_of_table`, `StrongParking.Remark127.remark_12_7_higher`, `StrongParking.Remark127.remark_12_7_printed_maps`, `StrongParking.Remark127.remark_12_7_covariants`, `StrongParking.Remark127.duality_Gmp3`, `StrongParking.Remark127.Gmp3_not_duality`, `StrongParking.Remark127.remark_12_7_determinants` (files `Remarks/S12_7.lean`, `S12_7b.lean`, `S12_7_Table.lean`, `S12_7_Converse.lean` and `S12_7_Determinants.lean`). Assumption, only in `remark_12_7_table` and `rank_three_of_table`: The list of the irreducible reflection groups of rank 3 with the degrees of G_24 to G_27 is the named hypothesis ShephardTodd1954_table_VII_rank_three: Shephard and Todd, Canad. J. Math. 6 (1954), Sections 2 and 3 and Table VII.

Formal text:

```lean
def ShephardTodd1954_table_VII_rank_three : Prop :=
  ∀ W : Subgroup (GL (Fin 3) ℂ), IsCRG W →
    (∃ (m q : ℕ) (_ : NeZero m), 2 ≤ m ∧ q ∣ m ∧ ConjTo W (Mon m q 3)) ∨ ConjTo W G23 ∨
    (ConjTo W G24 ∧ IsDegrees W ![4, 6, 14]) ∨ (ConjTo W G25 ∧ IsDegrees W ![6, 9, 12]) ∨
    (ConjTo W G26 ∧ IsDegrees W ![6, 12, 18]) ∨ (ConjTo W G27 ∧ IsDegrees W ![6, 12, 30])
```

Formal text:

```lean
theorem remark_12_7_table (shephardTodd1954 : ShephardTodd1954_table_VII_rank_three) {W : Subgroup (GL (Fin 3) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) (hR : ¬ IsRealGp W) {k : ℕ} (hk : 1 ≤ k) :
    NotRed W (k * h + 1)
```

Formal text:

```lean
theorem remark_12_7_converse :
    (∀ (d : ℕ) [NeZero d], 3 ≤ d → (IsCRG (Mon d d 3) ∧ IsDuality (Mon d d 3) (3 * d) ∧ ¬ IsRealGp (Mon d d 3)) ∧ (IsCRG (Mon d 1 3) ∧ IsDuality (Mon d 1 3) (2 * d) ∧ ¬ IsRealGp (Mon d 1 3))) ∧
    (IsCRG G24 ∧ IsDuality G24 14 ∧ ¬ IsRealGp G24) ∧ (IsCRG G25 ∧ IsDuality G25 12 ∧ ¬ IsRealGp G25) ∧
    (IsCRG G26 ∧ IsDuality G26 18 ∧ ¬ IsRealGp G26) ∧ (IsCRG G27 ∧ IsDuality G27 30 ∧ ¬ IsRealGp G27)
```

Formal text:

```lean
def DegenerateAt (W : Subgroup (GL (Fin 3) ℂ)) (D : ℕ) (T : Fin 3 → Po) (p₀ : Fin 3 → ℂ) (U : Set (Fin 3 → ℂ)) : Prop :=
  ∃ hT : IsSystem W D T,
    (∃ s : ℂ, s • p₀ ≠ 0 ∧ (∀ i, eval (s • p₀) (T i) = (s • p₀) i) ∧ ∀ u ∈ U, (Matrix.of fun i j => eval (s • p₀) (pderiv j (T i))) *ᵥ u = u) ∧
    (⟨T, hT.1⟩ : EqMaps W D) ∉ RedSys W D
```

Formal text:

```lean
theorem remark_12_7_systems :
    DegenerateAt G25 (1 * 12 + 1) T25 ![1, -1, 0] {u | u = ![0, 0, 1]} ∧
    DegenerateAt G26 (1 * 18 + 1) T26 ![1, 0, 0] {u | u 0 = 0} ∧
    DegenerateAt G24 (1 * 14 + 1) T24 ![1, 0, 0] {u | u 0 = 0} ∧
    DegenerateAt G27 (1 * 30 + 1) T27 ![0, 0, 1] {u | u 2 = 0}
```

Formal text:

```lean
def ShephardTodd1954_rank_three : Prop :=
  ∀ (W : Subgroup (GL (Fin 3) ℂ)) (h : ℕ), IsCRG W → IsDuality W h → ¬ IsRealGp W →
    (∃ (d : ℕ) (_ : NeZero d), 3 ≤ d ∧ ((ConjTo W (Mon d d 3) ∧ h = 3 * d) ∨ (ConjTo W (Mon d 1 3) ∧ h = 2 * d))) ∨
    (ConjTo W G24 ∧ h = 14) ∨ (ConjTo W G25 ∧ h = 12) ∨ (ConjTo W G26 ∧ h = 18) ∨ (ConjTo W G27 ∧ h = 30)
```

Formal text:

```lean
theorem rank_three_of_table (H : ShephardTodd1954_table_VII_rank_three) : ShephardTodd1954_rank_three
```

Formal text:

```lean
theorem remark_12_7_higher {W : Subgroup (GL (Fin 3) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {k : ℕ} (hk : 2 ≤ k) : NotRed W (k * h + 1)
```

Formal text:

```lean
theorem remark_12_7_printed_maps :
    ((∀ i, (T25 i).IsHomogeneous 13) ∧ (∀ (w : G25) x, (fun i => eval (mat w *ᵥ x) (T25 i)) = mat w *ᵥ fun i => eval x (T25 i)) ∧ ∀ x, (∀ i, eval x (T25 i) = 0) → x = 0) ∧
    ((∀ i, (T26 i).IsHomogeneous 19) ∧ (∀ (w : G26) x, (fun i => eval (mat w *ᵥ x) (T26 i)) = mat w *ᵥ fun i => eval x (T26 i)) ∧ ∀ x, (∀ i, eval x (T26 i) = 0) → x = 0) ∧
    ((∀ i, (T24 i).IsHomogeneous 15) ∧ (∀ (w : G24) x, (fun i => eval (mat w *ᵥ x) (T24 i)) = mat w *ᵥ fun i => eval x (T24 i)) ∧ ∀ x, (∀ i, eval x (T24 i) = 0) → x = 0) ∧
    ((∀ i, (T27 i).IsHomogeneous 31) ∧ (∀ (w : G27) x, (fun i => eval (mat w *ᵥ x) (T27 i)) = mat w *ᵥ fun i => eval x (T27 i)) ∧ ∀ x, (∀ i, eval x (T27 i) = 0) → x = 0)
```

Formal text:

```lean
theorem remark_12_7_covariants (f F F' F'' : Po) (hF : ∀ w ∈ ReflGroup f, ∀ x, eval ((w : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) F = eval x F)
    (hF' : ∀ w ∈ ReflGroup f, ∀ x, eval ((w : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) F' = eval x F') (hF'' : ∀ w ∈ ReflGroup f, ∀ x, eval ((w : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) F'' = eval x F'') :
    IsEquiv (ReflGroup f) (polar F F' *ᵥ grad F'') ∧ polar F F = 2 • adjugate (hess F)
```

Formal text:

```lean
variable {m q : ℕ} [NeZero m]
theorem duality_Gmp3 {W : Subgroup (GL (Fin 3) ℂ)} (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) (hm : 2 ≤ m) (hq : q ∣ m) (hG : ConjTo W (Mon m q 3)) :
    (q = m ∧ h = 3 * m) ∨ (q = 1 ∧ h = 2 * m)
```

Formal text:

```lean
variable {m q : ℕ} [NeZero m]
theorem Gmp3_not_duality {p : ℕ} (hpq : m = p * q) (hp : 1 < p) (hpm : p < m) (h : ℕ) : ¬ IsDuality (Mon m q 3) h
```

Formal text:

```lean
def IsReflFixing (f : Po) (g : GL (Fin 3) ℂ) : Prop :=
  IsOfFinOrder g ∧ (1 - (g : Matrix (Fin 3) (Fin 3) ℂ)).rank = 1 ∧ ∀ x, eval ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) f = eval x f
theorem remark_12_7_determinants :
    ((∀ g, IsReflFixing f24 g → (g : Matrix (Fin 3) (Fin 3) ℂ).det = -1) ∧ Subgroup.closure {g | IsReflFixing f24 g} = G24 ∧ ∀ w : G24, IsRefl w → (mat w).det = -1) ∧
    ((∀ g, IsReflFixing f27 g → (g : Matrix (Fin 3) (Fin 3) ℂ).det = -1) ∧ Subgroup.closure {g | IsReflFixing f27 g} = G27 ∧ ∀ w : G27, IsRefl w → (mat w).det = -1)
```

Formal text, in `StatementCheck.lean`:

```lean
theorem remark_12_8 {k : ℕ} (hk : 1 ≤ k) :
    (∀ (W : Subgroup (GL (Fin 3) ℂ)) (h : ℕ), IsCRG W → IsDuality W h → 2 ≤ k → HasNonreduced W (k * h + 1)) ∧
    ((∀ (d : ℕ) [NeZero d], 3 ≤ d → (∀ W, ConjTo W (NONREAL.Mon d d 3) → HasNonreduced W (k * (3 * d) + 1)) ∧ ∀ W, ConjTo W (NONREAL.Mon d 1 3) → HasNonreduced W (k * (2 * d) + 1)) ∧
      (∀ W, ConjTo W G24 → HasNonreduced W (k * 14 + 1)) ∧ (∀ W, ConjTo W G25 → HasNonreduced W (k * 12 + 1)) ∧
      (∀ W, ConjTo W G26 → HasNonreduced W (k * 18 + 1)) ∧ ∀ W, ConjTo W G27 → HasNonreduced W (k * 30 + 1)) ∧
    (∀ (W : Subgroup (GL (Fin 3) ℂ)) (h : ℕ), IsCRG W → IsDuality W h → ¬ IsRealGp W → HasNonreduced W (k * h + 1)) ∧
    (∀ (d : ℕ) [NeZero d], 3 ≤ d → (IsCRG (NONREAL.Mon d d 3) ∧ IsDuality (NONREAL.Mon d d 3) (3 * d) ∧ ¬ IsRealGp (NONREAL.Mon d d 3)) ∧
      (IsCRG (NONREAL.Mon d 1 3) ∧ IsDuality (NONREAL.Mon d 1 3) (2 * d) ∧ ¬ IsRealGp (NONREAL.Mon d 1 3))) ∧
    (IsCRG G24 ∧ IsDuality G24 14 ∧ ¬ IsRealGp G24) ∧ (IsCRG G25 ∧ IsDuality G25 12 ∧ ¬ IsRealGp G25) ∧
    (IsCRG G26 ∧ IsDuality G26 18 ∧ ¬ IsRealGp G26) ∧ (IsCRG G27 ∧ IsDuality G27 30 ∧ ¬ IsRealGp G27)
```

Formal text, in `RankThree/NotReduced.lean` and `RankThree/Statement.lean`:

```lean
theorem rank_three_notRed {W : Subgroup (GL (Fin 3) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) : NotRed W (h + 1)
theorem rank_three (W : Subgroup (GL (Fin 3) ℂ)) (h : ℕ) (fin : Finite W)
    (irr : ∀ U : Submodule ℂ (Fin 3 → ℂ), (∀ w : W, ∀ x ∈ U, ((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x ∈ U) → U = ⊥ ∨ U = ⊤)
    (gen_refl : Subgroup.closure {r : W | (1 - ((r : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)).rank = 1} = ⊤)
    (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ)
    (f_hom : ∀ i, (f i).IsHomogeneous (d i))
    (f_inv : ∀ i (w : W) x, eval (((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) (f i) = eval x (f i))
    (f_gen : ∀ p : MvPolynomial (Fin 3) ℂ, (∀ (w : W) x, eval (((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) p = eval x p) → ∃ q : MvPolynomial (Fin 3) ℂ, p = aeval f q)
    (θ_hom : ∀ j s, (θ j s).IsHomogeneous (ds j + 1))
    (θ_equiv : ∀ j (w : W) x, (fun s => eval (((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) (θ j s)) = ((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ fun s => eval x (θ j s))
    (θ_gen : ∀ F : Fin 3 → MvPolynomial (Fin 3) ℂ, (∀ (w : W) x, (fun s => eval (((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) (F s)) = ((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ fun s => eval x (F s)) →
      ∃ a : Fin 3 → MvPolynomial (Fin 3) ℂ, ∀ s, F s = ∑ j, aeval f (a j) * θ j s)
    (dual : ∀ i, d i + ds i = h) :
    ∃ T : Fin 3 → MvPolynomial (Fin 3) ℂ,
      (∀ i, (T i).IsHomogeneous (h + 1)) ∧
      (∀ (w : W) x, (fun s => eval (((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) (T s)) = ((w : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ fun s => eval x (T s)) ∧
      (∀ x, (∀ i, eval x (T i) = 0) → x = 0) ∧
      ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ (∀ i, eval x (T i) = x i) ∧
        ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ (Matrix.of fun i j => eval x (pderiv j (T i))) *ᵥ u = u
```

Differences and notes:

- `remark_12_8` has the remark in one theorem, without a cited theorem. First clause: `k ≥ 2` and every `W` with (D). Second clause: each group of the printed list, up to conjugation, and each `k ≥ 1`. Third clause: every `W` with (D) that is not real and every `k ≥ 1`. Fourth clause: each group of the list is an irreducible reflection group with (D) and is not real. `HasNonreduced W N` says that there is a system of degree `N` that is not reduced. So the theorem has all of the print but one sentence, the classification: that these groups are the only ones. `rank_three_of_table` has it, with the table as its hypothesis.
- `rank_three` is the sentence "For $k = 1$ there is one also" in the vocabulary of Mathlib, for every `W` of rank three with (D), real or not. The print takes the groups from the classification and gives a system for each one; the Lean proof treats all groups together and uses no list. Condition (D) is given by the basic invariants and the basic fields with $d_i + d_i^* = h$ in any order. The conclusion is written out: a fixed point $x \neq 0$ and a vector $u \neq 0$ with $dT(x)u = u$.
- Reader, who had only the Lean statements with neutral names and no text of the paper: `rank_three` is the printed sentence for `k = 1`, and STRONGER, because it includes the real groups. Another reader of the same kind read `remark_12_8` when its third clause still had the table as a hypothesis; the first, second and fourth clauses have not changed, and the third is the same without this hypothesis.
- `remark_12_7_determinants`: every reflection (of finite order) that fixes the printed `f_1` of `G_24` or `G_27` has the determinant `-1`; these reflections generate the group `G24` (`G27`), which is defined by the reflections of order 2 that fix `f_1`; and every reflection of the group has the determinant `-1`. Reader: STRONGER than the printed clause. It has no hypothesis. The reader made the comparison with an earlier wording of the clause, "because the reflections have the determinant $-1$", and of the two items, "the reflections that fix"; the print now says "the reflections of order $2$ that fix", which is the definition of `G24` and `G27` in Lean.
- The last conclusion (every `W` with (D) that is not real, every `k ≥ 1`) is the third clause of `remark_12_8`. The older theorem `remark_12_7_table` has it with the table as a hypothesis. Reader, on the older one: the conclusion is the printed one; WEAKER, because the table is a hypothesis. For `k ≥ 2` the theorem `remark_12_7_higher` has no such hypothesis; reader: STRONGER.
- The list of the groups: `remark_12_7_converse` says that each listed group is a finite irreducible reflection group, has (D) with the given `h` and is not real; it has no hypothesis. `rank_three_of_table` says that there are no others; it has the table of 1954 as its hypothesis. Reader: WEAKER for each of the two, because each has one direction only.
- The step from the table to the groups with (D) is proved here (`duality_Gmp3`, `Gmp3_not_duality`, for `G(m,p,3)`). The print cites Bessis 2015, Theorem 2.4, for it. The proposition `ShephardTodd1954_rank_three` is the result of this step. It is not a cited theorem, although it is a hypothesis of the tool `remark_12_7`.
- The four systems: `remark_12_7_systems` says for each printed map that it is a system of the printed degree, that it has a fixed point on the printed line with the eigenvalue 1 on the printed vector or plane, and that it is not reduced. Reader: SAME on these sentences. `remark_12_7_printed_maps` writes out the word "system" (SAME), and `remark_12_7_covariants` is the sentence on `H(F,F') grad F''` (STRONGER). The print reports an exact computation; here Lean checks it.
- Only the reading of the whole file, named at the top, took all these theorems together with the print.
- The table in Section B.7 and the text next to it report the exact computation of the paper: ranks of matrices modulo a prime, and the numbers `λ`. Lean proves by an argument of its own that 0 is the only zero of each map, and from this that the ranks over the complex numbers are 741, 1596, 990 and 4278 (`four_ranks`). That the ranks are the same modulo 107 has no Lean statement. The numbers `λ` and the leading coefficients of `f_2` and `f_3` have an entry of their own, "Section B.7", in the last part of this file.
- `Mon m q 3` is `G(m, m/q, 3)`. That `G24`, .., `G27`, with the printed generators, are the groups with these numbers in the table is a part of the hypothesis. `IsRealGp W` says that in some basis all matrices of `W` are real.
- The case $k = 1$ for $G_{29}$, $G_{32}$, $G_{33}$ and $G_{34}$ is the subject of [Corollary 12.10](#four-groups).

<a id="unitary-pair"></a>
## Theorem 12.9

Printed text (`strong:nr:pair`)

> Let $W$ satisfy (D), and call a degree $d$ \emph{unitary} if $d-1$ is prime to $h$. Suppose that there are unitary degrees $a$ and $b = ma < h$ with an integer $m \ge 2$. Then there is a system of degree $h+1$ that is not reduced.

Status: proved. Lean: `StrongParking.unitary_pair_general` in `Statements.lean`.

| Proof in `OpenCase.lean` | Proposition in `StrongParking.Challenge` | Theorem in `StrongParking.Solution` |
|---|---|---|
| `StrongParking.OpenCase.unitary_pair_general` | `Theorem_12_9` | `theorem_12_9` |

Formal text

```lean
theorem unitary_pair_general {n h a m : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d : Fin n → ℕ}
    (hW : IsCRG W) (hd : IsDegrees W d) (hD : IsDuality W h)
    (ha : OpenCase.UnitaryDegree d h a) (hm : 2 ≤ m)
    (hb : OpenCase.UnitaryDegree d h (m * a)) (hlt : m * a < h) :
    ∃ F, IsSystem W (h + 1) F ∧ ¬ PaperP.Reduced F
```

Differences and notes

- `IsCRG W` says that $W$ is a nontrivial finite irreducible complex reflection group. `IsDuality W h` is (D). The list $d$ in `IsDegrees W d` may be given in any order. The proof matches it to the degrees witnessing (D) by a permutation.
- `UnitaryDegree d h k` requires both that $k$ occurs in $d$ and that $\gcd(k-1,h)=1$. The multiplier $m$ here is the integer in $b=ma$. Since $m\ge 2$, a natural number suffices. Positivity of $a$ gives $a<ma<h$.
- The conclusion requires an equivariant homogeneous polynomial map of degree $h+1$ with only the zero $0$ and with eigenvalue $1$ in the derivative at some fixed point. There is no classification hypothesis or assumption that $h$ is a sum of lower unitary degrees.
- The proof uses the [two local facts](#four-local). The quotient pencil and a power of the degree $a$ invariant give nonvanishing invariants of weights $h+a-ma$ and $(m-1)a$. Lean splits each weight into summands admitting both a nonvanishing invariant and a separating field. For the part of Step 3 needed when no further split is possible, it uses an invariant gradient and polynomial bounds on the quotient line.

<a id="four-groups"></a>
## Corollary 12.10

Printed text (`strong:nr:four`):

> Let $W$ be $G_{29}$, $G_{32}$, $G_{33}$ or $G_{34}$. Then there is a system of degree $h+1$ that is not reduced.

Status: proved. Lean: `StrongParking.Statement.corollary_12_10`, `StrongParking.Statement.named_groups_exist` (file `StatementCheck.lean`), for four groups that are defined by generating reflections, up to conjugation. First form, for each group with the printed degrees and (D): `StrongParking.G29`, `StrongParking.G32`, `StrongParking.G33`, `StrongParking.G34` in `Statements.lean`, from the theorems of the same names in `StrongParking.OpenCase` (`OpenCase.lean`). Second form, for the groups of four explicit matrices and without the conditions on the degrees and (D): `StrongParking.G29Corollary.corollary` (`Remarks/G29Corollary.lean`), `StrongParking.GramCorollary.corollary32`, `StrongParking.GramCorollary.corollary33`, `StrongParking.GramCorollary.corollary34` (`Remarks/GramCorollary.lean`), with `StrongParking.G29Matrix.main` (`Remarks/G29Matrix.lean`) and `StrongParking.GramDuality.duality32`, `StrongParking.GramDuality.duality33`, `StrongParking.GramDuality.duality34` (`Remarks/GramDuality.lean`).

The step from the matrix groups to the names $G_{29}$, $G_{32}$, $G_{33}$ and $G_{34}$ of the published list is not proved in Lean. It uses the list of Shephard and Todd (Canad. J. Math. 6 (1954), Table VII).

| Proof in `OpenCase.lean` | Proposition in `StrongParking.Challenge` | Theorem in `StrongParking.Solution` |
|---|---|---|
| `StrongParking.OpenCase.G29` | `Theorem_12_9_G29` | `theorem_12_9_G29` |
| `StrongParking.OpenCase.G32` | `Theorem_12_9_G32` | `theorem_12_9_G32` |
| `StrongParking.OpenCase.G33` | `Theorem_12_9_G33` | `theorem_12_9_G33` |
| `StrongParking.OpenCase.G34` | `Theorem_12_9_G34` | `theorem_12_9_G34` |

Formal text:

```lean
theorem G29 {W : Subgroup (GL (Fin 4) ℂ)} (hW : IsCRG W)
    (hd : IsDegrees W ![4, 8, 12, 20]) (hD : IsDuality W 20) :
    ∃ F, IsSystem W 21 F ∧ ¬ PaperP.Reduced F
```

Formal text:

```lean
theorem G32 {W : Subgroup (GL (Fin 4) ℂ)} (hW : IsCRG W)
    (hd : IsDegrees W ![12, 18, 24, 30]) (hD : IsDuality W 30) :
    ∃ F, IsSystem W 31 F ∧ ¬ PaperP.Reduced F
```

Formal text:

```lean
theorem G33 {W : Subgroup (GL (Fin 5) ℂ)} (hW : IsCRG W)
    (hd : IsDegrees W ![4, 6, 10, 12, 18]) (hD : IsDuality W 18) :
    ∃ F, IsSystem W 19 F ∧ ¬ PaperP.Reduced F
```

Formal text:

```lean
theorem G34 {W : Subgroup (GL (Fin 6) ℂ)} (hW : IsCRG W)
    (hd : IsDegrees W ![6, 12, 18, 24, 30, 42]) (hD : IsDuality W 42) :
    ∃ F, IsSystem W 43 F ∧ ¬ PaperP.Reduced F
```

Formal text of the second form. First the groups:

```lean
def sr (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Matrix (Fin n) (Fin n) ℂ := 1 - vecMulVec (Pi.single i 1) (A i)

def grp (A : Matrix (Fin n) (Fin n) ℂ) : Subgroup (GL (Fin n) ℂ) := Subgroup.closure {g | ∃ i, (g : Matrix (Fin n) (Fin n) ℂ) = sr A i}

def H29 : Matrix (Fin 4) (Fin 4) ℂ := !![2, -1, 0, 0; -1, 2, -1, 1 - Complex.I; 0, -1, 2, -1; 0, 1 + Complex.I, -1, 2]

def W29 : Subgroup (GL (Fin 4) ℂ) := grp H29

def M32 (ω : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![1 - ω, -1 - ω, 0, 0; 1 + ω, 1 - ω, 1 + ω, 0; 0, -1 - ω, 1 - ω, -1 - ω; 0, 0, 1 + ω, 1 - ω]

def M33 (ω : ℂ) : Matrix (Fin 5) (Fin 5) ℂ := !![2, -1, 0, 0, 0; -1, 2, -1, -1, 0; 0, -1, 2, 1 + ω, -1 - ω; 0, -1, -ω, 2, 0; 0, 0, ω, 0, 2]

def M34 (ω : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := !![2, -1, 0, 0, 0, 0; -1, 2, -1, -1, 0, 0; 0, -1, 2, 1 + ω, -1 - ω, 0; 0, -1, -ω, 2, 0, 0; 0, 0, ω, 0, 2, 1 + ω; 0, 0, 0, 0, -ω, 2]
```

The degrees and (D) for these groups:

```lean
theorem G29Matrix.main : IsCRG W29 ∧ IsDuality W29 20 ∧ IsDegrees W29 ![4, 8, 12, 20]

theorem duality32 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : IsCRG (grp (M32 ω)) ∧ IsDuality (grp (M32 ω)) 30 ∧ IsDegrees (grp (M32 ω)) ![12, 18, 24, 30]

theorem duality33 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : IsCRG (grp (M33 ω)) ∧ IsDuality (grp (M33 ω)) 18 ∧ IsDegrees (grp (M33 ω)) ![4, 6, 10, 12, 18]

theorem duality34 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : IsCRG (grp (M34 ω)) ∧ IsDuality (grp (M34 ω)) 42 ∧ IsDegrees (grp (M34 ω)) ![6, 12, 18, 24, 30, 42]
```

The four cases:

```lean
theorem G29Corollary.corollary : ∃ F, IsSystem W29 21 F ∧ ¬ PaperP.Reduced F

theorem corollary32 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ∃ F, PARKDEGEN.IsSystem (grp (M32 ω)) 31 F ∧ ¬ PaperP.Reduced F

theorem corollary33 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ∃ F, PARKDEGEN.IsSystem (grp (M33 ω)) 19 F ∧ ¬ PaperP.Reduced F

theorem corollary34 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ∃ F, PARKDEGEN.IsSystem (grp (M34 ω)) 43 F ∧ ¬ PaperP.Reduced F
```

The third form, with definitions of the four names (`Remarks/NamedGroups.lean`):

```lean
def Conj (W G : Subgroup (GL (Fin n) ℂ)) : Prop := ∃ g : GL (Fin n) ℂ, W.map (MulAut.conj g).toMonoidHom = G
def IsG29 (W : Subgroup (GL (Fin 4) ℂ)) : Prop := Conj W W29
def IsG32 (W : Subgroup (GL (Fin 4) ℂ)) : Prop := ∃ ω : ℂ, IsPrimitiveRoot ω 3 ∧ Conj W (grp (M32 ω))
def IsG33 (W : Subgroup (GL (Fin 5) ℂ)) : Prop := ∃ ω : ℂ, IsPrimitiveRoot ω 3 ∧ Conj W (grp (M33 ω))
def IsG34 (W : Subgroup (GL (Fin 6) ℂ)) : Prop := ∃ ω : ℂ, IsPrimitiveRoot ω 3 ∧ Conj W (grp (M34 ω))
```

Formal text, in `StatementCheck.lean`:

```lean
theorem corollary_12_10 :
    (∀ W : Subgroup (GL (Fin 4) ℂ), IsG29 W → (IsCRG W ∧ IsDuality W 20 ∧ IsDegrees W ![4, 8, 12, 20]) ∧ HasNonreduced W (20 + 1)) ∧
    (∀ W : Subgroup (GL (Fin 4) ℂ), IsG32 W → (IsCRG W ∧ IsDuality W 30 ∧ IsDegrees W ![12, 18, 24, 30]) ∧ HasNonreduced W (30 + 1)) ∧
    (∀ W : Subgroup (GL (Fin 5) ℂ), IsG33 W → (IsCRG W ∧ IsDuality W 18 ∧ IsDegrees W ![4, 6, 10, 12, 18]) ∧ HasNonreduced W (18 + 1)) ∧
    ∀ W : Subgroup (GL (Fin 6) ℂ), IsG34 W → (IsCRG W ∧ IsDuality W 42 ∧ IsDegrees W ![6, 12, 18, 24, 30, 42]) ∧ HasNonreduced W (42 + 1)

theorem named_groups_exist : IsG29 G29Matrix.W29 ∧ ∃ ω : ℂ, IsPrimitiveRoot ω 3 ∧ IsG32 (GramGroup.grp (GramDuality.M32 ω)) ∧ IsG33 (GramGroup.grp (GramDuality.M33 ω)) ∧ IsG34 (GramGroup.grp (GramDuality.M34 ω))
```

Differences and notes:

- Third form: `corollary_12_10` is the printed statement for these definitions, and it has no hypothesis. It says also that each of the groups is an irreducible reflection group with (D) and with the printed degrees. `named_groups_exist`: each definition has a member. The third form is not in `Challenge.lean`, for the reason that the last note gives for the second form.
- First form (`G29`, `G32`, `G33`, `G34`): the four statements quantify over every nontrivial finite irreducible complex reflection group with the indicated degrees and (D). The group names refer to the table in the proof of the corollary. The paper takes its degrees from Shephard and Todd (1954), Table VII, and uses well-generation for (D). Lean takes the degree list and (D) as conditions on `W`.
- Second form: `grp A` is the group that the matrices of the maps $x \mapsto x - (A_i x)\,e_i$ generate, where $A_i$ is the row $i$ of $A$. For the matrices `H29`, `M32 ω`, `M33 ω` and `M34 ω`, with each primitive third root of unity `ω`, Lean proves that this group is a nontrivial finite irreducible reflection group with the printed degrees and with (D). The proof uses finite checks on the one matrix of size 4, 5 or 6 that defines the group, and no list of the elements, no group order and no published theorem.
- The names. In the third form they are definitions. No Lean theorem says that the four matrix groups are $G_{29}$, $G_{32}$, $G_{33}$ and $G_{34}$. For this step we use the classification of Shephard and Todd, which Lean does not prove: in their list the group of rank 4 with the degrees 4, 8, 12, 20 is $G_{29}$, the group of rank 4 with the degrees 12, 18, 24, 30 is $G_{32}$, the group of rank 5 with the degrees 4, 6, 10, 12, 18 is $G_{33}$, the group of rank 6 with the degrees 6, 12, 18, 24, 30, 42 is $G_{34}$, and no other group in the list has one of these four sets of degrees.
- Reader of the second form, given the Lean statements with their definitions first and the printed text after that: SAME for each of the four. It notes that the print gives a name and Lean the group of explicit matrices, and that the step between them is outside of Lean; that the theorems on the degrees and (D) say more than the corollary; and that Lean covers both primitive third roots of unity ([`READERS.md`](READERS.md), Section 7).
- Reader of the first form, given only the Lean statements: it named the groups G29, G32, G33 and G34 from the hypotheses and reported no hypothesis that weakens a statement. Reader, given the earlier printed theorem and the Lean statements: DIFFERENT for each of the four, because the text in front of it did not show that the degree list and (D) single out the named group, or that the named group has (D). These two facts are classical (Shephard and Todd 1954; Bessis 2015) and are not proved in Lean for the names. For the four matrix groups the second form has a proof of (D).
- `PARKDEGEN.IsSystem` requires equivariance, homogeneity and no zero other than the origin. The negation of `PaperP.Reduced` says that at some fixed point the derivative fixes a nonzero vector.
- The four proofs apply [Theorem 12.9](#unitary-pair) with $m=2$ and the respective pairs $(4,8)$, $(12,24)$, $(6,12)$ and $(6,12)$. The proposition and solution names retain `12_9` from the earlier numbering of the four cases. The second form applies the first form to the matrix groups; it is not in `Challenge.lean`, because it uses the definitions `grp` and the matrices of `Remarks/`.

## Proposition 13.1

Printed text:

> The map $\Theta$ of $I_2(m)$ for the invariants $zw$ and $-(z^m+w^m)$ is $\Theta(z,w) = (Q_{m,k}(z,w), Q_{m,k}(w,z))$ with
>
> $$Q_{m,k}(z,w) = \sum_{j=0}^{k} \binom{2k+1}{2j}\, z^{m(k-j)+1}\,w^{mj} .$$

Status: proved. Lean: `StrongParking.proposition_dihedral`.

Formal text:

```lean
theorem proposition_dihedral {m : ℕ} (hm : 3 ≤ m) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1) (k : ℕ) (z w : ℂ) :
    Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] = ![∑ j ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * j) : ℂ) * z ^ (m * (k - j) + 1) * w ^ (m * j),
      ∑ j ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * j) : ℂ) * w ^ (m * (k - j) + 1) * z ^ (m * j)]
```

Differences and notes:

- No difference in content.
- Second proof: `ShortProofs.S13_1.proposition_dihedral_short` in `ShortProofs/S13_1.lean`, with the same statement. It follows the printed proof.

## Proposition 13.2

Printed text:

> The fixed points of $\Theta$ are the points of the $W$-orbits of the points $p$ in Table 1. The map $(uW_{\operatorname{Fix}(v_0)}; v_0, \ldots, v_k) \mapsto u\,p$ is a bijection $\mathrm{Park}_c(k) \to V^{\Theta}$. It commutes with $W$ and carries $g$ to multiplication by $\omega_0$.

Status: proved. Lean: `StrongParking.proposition_points`, `StrongParking.table_roots`, `StrongParking.table_sizes`, `StrongParking.table_numbers`.

Formal text:

```lean
variable {m : ℕ}
theorem proposition_points (hm : 3 ≤ m) {K : ℕ} {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1) :
    (∀ v : Fin (K + 1 + 1) → Dih m, (∃ C, (C, v) ∈ LPark (cD m) (K + 1)) ↔ ∃ p, Row m (K + 1) v p) ∧
    (∀ v p p', Row m (K + 1) v p → Row m (K + 1) v p' → p = p') ∧
    {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} = {x | ∃ (v : _) (p : _) (u : Dih m), Row m (K + 1) v p ∧ x = mat u *ᵥ p} ∧
    ∃ Φ : Set (Dih m) × (Fin (K + 1 + 1) → Dih m) → (Fin 2 → ℂ),
      (∀ u v p, Row m (K + 1) v p → Φ (cosetFix u (v 0), v) = mat u *ᵥ p) ∧
      Set.BijOn Φ (LPark (cD m) (K + 1)) {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} ∧
      (∀ w, ∀ a ∈ LPark (cD m) (K + 1), Ract w a ∈ LPark (cD m) (K + 1) ∧ Φ (Ract w a) = mat w *ᵥ Φ a) ∧
      ∀ a ∈ LPark (cD m) (K + 1), Rgen (cD m) a ∈ LPark (cD m) (K + 1) ∧ Φ (Rgen (cD m) a) = om (K + 1) m • Φ a
```

Formal text:

```lean
variable {m : ℕ}
theorem table_roots (hm : 3 ≤ m) {k : ℕ} (hk : k ≠ 0) {v : Fin (k + 1) → Dih m} {p : Fin 2 → ℂ} (H : Row m k v p) :
    ∃ t1 t2, Roots m k v t1 t2 ∧ ∀ t, IsRt (Dih m) (fD m) 1 (Pm (fD m) p) t ↔ t = t1 ∨ t = t2
```

Formal text:

```lean
variable {m : ℕ}
theorem table_sizes (hm : 3 ≤ m) {k : ℕ} (hk : k ≠ 0) {v : Fin (k + 1) → Dih m} {p : Fin 2 → ℂ} (H : Row m k v p) :
    Set.ncard (Set.range fun u : Dih m => mat u *ᵥ p) = if v 0 = cD m then 1 else if v 0 = 1 then 2 * m else m
```

Formal text:

```lean
variable {m : ℕ}
theorem table_numbers (hm : 3 ≤ m) (k : ℕ) :
    Set.ncard {v : Fin (k + 1) → Dih m | ∃ j, 1 ≤ j ∧ j ≤ k ∧ v = one k j (cD m)} = k ∧
    Set.ncard {v : Fin (k + 1) → Dih m | ∃ (j : ℕ) (l : ℤ), 1 ≤ j ∧ j ≤ k ∧ v = two k 0 j (sD m l) (sD m (l - 1))} = k * m ∧
    Set.ncard {v : Fin (k + 1) → Dih m | ∃ (i j : ℕ) (l : ℤ), 1 ≤ i ∧ i < j ∧ j ≤ k ∧ v = two k i j (sD m l) (sD m (l - 1))} = k.choose 2 * m
```

Differences and notes:

- Reader, statement against the print: STRONGER: it adds that the rows of Table 1 are exactly the tuples of `Park_c(k)` and that a tuple has one point `p`.
- Four Lean theorems: the first two columns of the table with the fixed points, the roots, the sizes of the orbits, and the numbers of the orbits.
- The roots of a point are given as a set. Lean does not say which of them are double roots.

## Proposition 13.3

Printed text:

> Let $k \ge 1$. In the following cases the basic invariants are the coefficients of the monic polynomial $\chi$, defined in each case, that are not constant functions on $V$. In (C), $x_1 \cdots x_n$ takes the place of $\chi(0)$.
>
> **(A)** Let $W = S_h$, $h \ge 2$, act on $V = \{x \in \mathbb C^h : x_1 + \cdots + x_h = 0\}$. Let $\chi(z) = \prod_{i=1}^h(z - x_i)$, let $f_n = \chi(0)$, and let
>
> $$\chi^{k+1} = q\,\chi' + r, \qquad \deg r < h-1 .$$
>
> Then $\Theta(x)_i = (-1)^kh\,q(x_i)$ for $1 \le i \le h$.
>
> **(B)** Let $W = G(d,1,n)$ with $d \ge 2$, $n \ge 1$, so $h = dn$. Let $X_i = x_i^d$ and $\chi(z) = \prod_{i=1}^n(z - X_i)$, let $f_n = \chi(0)$, and let
>
> $$\chi^{k+1} = q\,z\chi' + r, \qquad \deg r < n .$$
>
> Then $\Theta(x)_i = (-1)^kn\,x_i\,q(X_i)$ for $1 \le i \le n$.
>
> **(C)** Let $W = G(d,d,n)$ with $d, n \ge 2$ and $(d,n) \ne (2,2)$, so $h = d(n-1)$. Let $X_i$ and $\chi$ be as in (B), let $f_n$ be the coefficient of $z$ in $\chi$, and let
>
> $$\chi\,(\chi')^k = q\,(z\chi' - \chi) + r, \qquad \deg r < n .$$
>
> Then $\Theta(x)_i = (-1)^k(n-1)\,x_i\,q(X_i)$ for $1 \le i \le n$.

Status: proved. Lean: `StrongParking.proposition_explicit_A`, `StrongParking.proposition_explicit_B`, `StrongParking.proposition_explicit_C`.

Formal text:

```lean
variable {n : ℕ}
theorem proposition_explicit_A (hn : 0 < n) {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0) :
    (∃ f d θ ds last, ∃ (σ : Equiv.Perm (Fin n)) (M0 M1 : _), Setting (Wg φ 1 False) f d θ ds last (n + 1) ∧ (σ last : ℕ) = 0 ∧
      (∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (φ x i))).coeff (σ j)) ∧ IsPencil f θ last M0 M1) ∧
    ∀ f d θ ds last h (σ : Equiv.Perm (Fin n)) M0 M1, Setting (Wg φ 1 False) f d θ ds last h → (σ last : ℕ) = 0 →
      (∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (φ x i))).coeff (σ j)) → IsPencil f θ last M0 M1 →
      ∀ k, 1 ≤ k → ∀ (x : Fin n → ℂ) (q r : Polynomial ℂ),
        (∏ i, (Polynomial.X - Polynomial.C (φ x i))) ^ (k + 1) = q * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (φ x i))) + r → r.degree < n →
        h = n + 1 ∧ ∀ i, φ (Theta f θ last h M0 M1 k x) i = (-1) ^ k * (n + 1) * q.eval (φ x i)
```

Formal text:

```lean
variable {n : ℕ}
theorem proposition_explicit_B (hn : 0 < n) {e : ℕ} (he : 2 ≤ e) :
    (∃ f d θ ds last, ∃ (σ : Equiv.Perm (Fin n)) (M0 M1 : _), Setting (Wg (n := n) LinearMap.id e False) f d θ ds last (e * n) ∧ (σ last : ℕ) = 0 ∧
      (∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) ∧ IsPencil f θ last M0 M1) ∧
    ∀ f d θ ds last h (σ : Equiv.Perm (Fin n)) M0 M1, Setting (Wg (n := n) LinearMap.id e False) f d θ ds last h → (σ last : ℕ) = 0 →
      (∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) → IsPencil f θ last M0 M1 →
      ∀ k, 1 ≤ k → ∀ (x : Fin n → ℂ) (q r : Polynomial ℂ),
        (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) ^ (k + 1) = q * (Polynomial.X * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e)))) + r → r.degree < n →
        h = e * n ∧ ∀ i, Theta f θ last h M0 M1 k x i = (-1) ^ k * n * x i * q.eval (x i ^ e)
```

Formal text:

```lean
variable {n : ℕ}
theorem proposition_explicit_C {e : ℕ} (he : 2 ≤ e) (hn : 2 ≤ n) (hen : ¬(e = 2 ∧ n = 2)) :
    (∃ f d θ ds last, ∃ (σ : Equiv.Perm (Fin n)) (M0 M1 : _), Setting (Wg (n := n) LinearMap.id e True) f d θ ds last (e * (n - 1)) ∧ (σ last : ℕ) = 1 ∧
      (∀ x j, eval x (f j) = if (σ j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) ∧ IsPencil f θ last M0 M1) ∧
    ∀ f d θ ds last h (σ : Equiv.Perm (Fin n)) M0 M1, Setting (Wg (n := n) LinearMap.id e True) f d θ ds last h → (σ last : ℕ) = 1 →
      (∀ x j, eval x (f j) = if (σ j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) → IsPencil f θ last M0 M1 →
      ∀ k, 1 ≤ k → ∀ (x : Fin n → ℂ) (q r : Polynomial ℂ),
        (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) ^ k =
          q * (Polynomial.X * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) - ∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) + r → r.degree < n →
        h = e * (n - 1) ∧ ∀ i, Theta f θ last h M0 M1 k x i = (-1) ^ k * (n - 1) * x i * q.eval (x i ^ e)
```

Differences and notes:

- Reader, statement against the print: STRONGER: it adds that such basic invariants and a pencil exist, and it has the formula for every choice of the fields.
- One Lean theorem for each family of groups. `V` for the type A is given by any injective linear map onto the space of the vectors with the sum 0.
- The Lean proof is not the printed one.

## Lemma A.1

Printed text:

> Let $p, q \in [1,c]$.
>
> **(1)** If $\operatorname{Fix}(p) = \operatorname{Fix}(q)$, then $p = q$.
>
> **(2)** $p \le q$ if and only if $\operatorname{Fix}(q) \subseteq \operatorname{Fix}(p)$.

Status: proved. Lean: `StrongParking.lemma_order`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}
theorem lemma_order (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) {p q : W} (hp : absLe p c) (hq : absLe q c) :
    ({y : Fin n → ℂ | mat p *ᵥ y = y} = {y | mat q *ᵥ y = y} → p = q) ∧
    (absLe p q ↔ {y : Fin n → ℂ | mat q *ᵥ y = y} ⊆ {y | mat p *ᵥ y = y})
```

Differences and notes:

- Reader, statement against the print: SAME.
- No difference in content.

## Lemma A.2

Printed text:

> Let $p \in [1,c]$ and $X \coloneqq \operatorname{Fix}(p)$. A reflection $r \in \mathcal R$ with $r \le p$ lies in $W_X$, and the reflections $r \le p$ generate $W_X$.

Status: proved. Lean: `StrongParking.lemma_parabolic`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}
theorem lemma_parabolic (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) {p : W} (hp : absLe p c) :
    (∀ r : W, IsRefl r → absLe r p → ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat r *ᵥ y = y) ∧
    (Subgroup.closure {r : W | IsRefl r ∧ absLe r p} : Set W) = {g : W | ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y}
```

Differences and notes:

- The proof of `lemma_parabolic` in `Library/` is not the printed one.
- Second proof: `ShortProofs.SA_2.lemma_parabolic_short` in `ShortProofs/SA_2.lean`, with the same statement. It follows the printed proof, except that classes of sheets modulo the subgroup generated by the reflections below `p` take the place of the group `G` and its subgroup `L`.

## Proposition A.3

Printed text:

> Let $k \ge 1$. The map
>
> $$(uW_{\operatorname{Fix}(v_0)}; v_0, \ldots, v_k) \longmapsto \bigl(uW_{\operatorname{Fix}(p_1)} \subseteq uW_{\operatorname{Fix}(p_2)} \subseteq \cdots \subseteq uW_{\operatorname{Fix}(p_k)}\bigr) ,$$
>
> with $p_i \coloneqq v_0v_1 \cdots v_{i-1}$, is a bijection from $\mathrm{Park}_c(k)$ onto the set of chains $uW_{\operatorname{Fix}(p_1)} \subseteq \cdots \subseteq uW_{\operatorname{Fix}(p_k)}$ with $u \in W$ and $p_1, \ldots, p_k \in [1,c]$. For $p \in [1,c]$ the group $W_{\operatorname{Fix}(p)}$ is generated by the reflections $r \le p$.

Status: proved. Lean: `StrongParking.proposition_chains`.

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}
theorem proposition_chains (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) {k : ℕ} (hk : 1 ≤ k) :
    (∃ Ψ : Set W × (Fin (k + 1) → W) → Fin k → Set W,
      (∀ (u : W) (v : Fin (k + 1) → W), (cosetFix u (v 0), v) ∈ LPark c k → ∀ i : Fin k, Ψ (cosetFix u (v 0), v) i = cosetFix u (pprod v (i + 1))) ∧
      Set.BijOn Ψ (LPark c k) {C | (∃ (u : W) (p : Fin k → W), (∀ i, absLe (p i) c) ∧ ∀ i, C i = cosetFix u (p i)) ∧ ∀ i j, i ≤ j → C i ⊆ C j}) ∧
    ∀ p : W, absLe p c → (Subgroup.closure {r : W | IsRefl r ∧ absLe r p} : Set W) = {g : W | ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y}
```

Differences and notes:

- The index `i : Fin k` in Lean is the printed `i + 1`.
- Second proof: `ShortProofs.SA_3.proposition_chains_short` in `ShortProofs/SA_3.lean`, with the same statement. It follows the printed proof. It uses the proof of Lemma A.2 in `ShortProofs/SA_2.lean`.

## Proposition B.1

Printed text:

> Let $n \ge 3$ and $k \ge 1$. Then there is a system of $(W,k)$ that is not reduced.

Status: proved. Lean: `StrongParking.not_reduced_exists`.

Formal text:

```lean
theorem not_reduced_exists {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c)
    (h : ¬ InRange n (m + 1) (orderOf c)) : ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ)
```

Differences and notes:

- The Lean theorem has the hypothesis that none of the three cases of Theorem 12.1 holds (`InRange`, with `m + 1` for `k`). For `n ≥ 3` this is true, so the print is the case `n ≥ 3` of the Lean statement.
- `Choice` is "system". "Not reduced" is said of the ring `ℂ[x] / (T_1 - x_1, ..., T_n - x_n)` of the fixed points: this ring is not reduced. It is the same condition, because the derivative of `T - x` is invertible at each fixed point exactly when all fixed points have multiplicity one.
- The Lean proof follows a different route from the printed proof.
- Second proof: `ShortProofs.SB_1.not_reduced_exists_short` in `ShortProofs/SB_1.lean`, with the same statement. It has the plan of the printed proof (a hyperplane of maps without a system, an even and an odd case), but a generic zero over a function field takes the place of the incidence variety, and the vertex line comes from theorems of `Library/`.
- Uniform proof along Appendix B: `AppendixB.not_reduced_exists` in `ShortProofs/AppendixBNotReduced.lean`, with the files `AppendixBDegreeThree.lean`, `AppendixBEndNode.lean` and `AppendixBLinearSpaces.lean`. It has exactly the same type, and the last line of the file checks this. For `n ≥ 3` it is `AppendixB.not_reduced_three`, the printed proposition, and the steps follow the print, with no case split on the type of `W`. The case `n = 2`, which the appendix does not treat, uses the library theorem `PARKRANGE.fuss`. The differences from the print (for example a general zero in the place of the incidence variety) are in the first comment of each file.
- Reader, for `AppendixB.not_reduced_three` and the printed proposition: SAME. A system is not reduced means here that the ring `ℂ[V]/(T - id)` is not reduced, which is equivalent by the Jacobian criterion (Section 3.2).
- The facts (R1) to (R4) and the steps of Sections B.2 to B.4 have entries of their own in the last part of this file.

## Lemma B.2

Printed text:

> Let $n \ge 3$. If $h$ is odd, then $d_2 = 3$, that is, $W$ has an invariant of degree $3$ that is not $0$.

Status: proved. Lean: `StrongParking.SecondDegree.second_degree` (file `Remarks/SecondDegree.lean`), with `AppendixB.degree_three`, `AppendixB.second_degree_three` (files `ShortProofs/AppendixBDegreeThree.lean`, `ShortProofs/AppendixBNotReduced.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem second_degree (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hn : 3 ≤ n) (hodd : Odd (orderOf c)) :
    (∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ), BasicInv (cx W) f d ∧ Monotone d) ∧
    (∀ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ), BasicInv (cx W) f d → Monotone d → d ⟨1, by omega⟩ = 3) ∧
    ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧ g.IsHomogeneous 3 ∧ ∀ (w : cx W) x, eval (mat w *ᵥ x) g = eval x g
```

Differences and notes:

- Reader: `second_degree` FAITHFUL, the whole lemma in one theorem and no added hypothesis. `degree_three` SAME. `second_degree_three` SAME.
- `second_degree` has three clauses: basic invariants with increasing degrees `d` exist; for each such system `d_2 = 3` (`d_2` is the entry with the index 1); there is an invariant that is not 0 and is homogeneous of degree 3. The invariant has complex coefficients.
- `second_degree_three` has the hypothesis `3 ≤ d_2` (`hd3`). It is true for `n ≥ 3` by (R1), `StrongParking.TextFacts.facts_one`. `second_degree` does not have it.
- The formal text of `degree_three` and `second_degree_three` and the steps of the proof are in the entry on Section B.2.

## Proposition B.3

Printed text:

> Let $n \ge 3$ and $k \ge 1$.
>
> **(1)** The linear form $\Upsilon$ is not $0$ on $\mathcal A$, so $\mathcal H_v$ is a hyperplane of $\mathcal A$.
>
> **(2)** $\mathcal H_v$ contains a system.
>
> **(3)** Let $b$ be the number of lines $\mathbb C wv$ with $w \in W$. Then $b \ge n$. Every system $T \in \mathcal H_v$ has a fixed point $y = sv$ with $s \ne 0$. There are exactly $bkh$ distinct points $\omega^jwy$ with $w \in W$ and $j \in \mathbb Z$, each of them is a fixed point of $T$ of multiplicity at least $2^{n-1}$, and
>
> $$|V^T| \le (kh+1)^n - (2^{n-1}-1)\,bkh .$$
>
> Text after the proof: In particular $|V^T| \le (kh+1)^n - (2^{n-1}-1)\,nkh$ for every system $T \in \mathcal H_v$.

Status: proved. Lean: `StrongParking.EndNodeLines.hyperplane_lines` (file `Remarks/EndNodeLines.lean`), `StrongParking.NewHyperplane.hyperplane`, `StrongParking.NewMultiplicity.few_points`, `StrongParking.GapMultiplicity.hyperplane_count` (files `Remarks/EndNodeHyperplane.lean`, `Remarks/MultiplicityBound.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} {m : ℕ}
def Eqv (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (D : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ i, (T i).IsHomogeneous D) ∧ ∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (C86.cM W w *ᵥ x) (T i) = ∑ j, C86.cM W w i j * eval x (T j)
theorem hyperplane (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    oc α a ≠ 0 ∧ (∀ j, j ≠ a → oc α a ⬝ᵥ ac α j = 0) ∧ ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T, Eqv W ((m + 1) * orderOf c + 1) T → ∃ l : ℂ, (∀ i, eval (oc α a) (T i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T i) = (l + Υ T) * u i) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ (∀ v ∈ ComplexParking.VT T, PARKDEGEN.mult T v = 1) ∧ Υ T ≠ 0) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ Υ T = 0) ∧
      ∀ T, PARKSTRONG.Choice W c m T → Υ T = 0 → ∃ r : ℂ, r ≠ 0 ∧ r • oc α a ∈ ComplexParking.VT T ∧
        (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) → (∀ y ∈ NewMultiplicity.orb W ω (r • oc α a), y ∈ ComplexParking.VT T ∧ 2 ^ (n - 1) ≤ PARKDEGEN.mult T y) ∧
          n * ((m + 1) * orderOf c) ≤ (NewMultiplicity.orb W ω (r • oc α a)).ncard) ∧
        (ComplexParking.VT T).ncard + n * ((m + 1) * orderOf c) * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n
```

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
def orb (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (ω : ℂ) (x : Fin n → ℂ) : Set (Fin n → ℂ) := {y | ∃ (j : ℕ) (w : W), y = ω ^ j • (C86.cM W w *ᵥ x)}
theorem few_points {m : ℕ} (hn : 3 ≤ n) (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m T ∧ ∃ x ∈ VT T, x ≠ 0 ∧
      (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) → (∀ y ∈ orb W ω x, y ∈ VT T ∧ 2 ^ (n - 1) ≤ mult T y) ∧ n * ((m + 1) * orderOf c) ≤ (orb W ω x).ncard) ∧
      (VT T).ncard + n * ((m + 1) * orderOf c) * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n
```

Formal text (`Remarks/HyperplanePointCount.lean`):

```lean
variable {n : ℕ}
variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}
theorem hyperplane_count (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    oc α a ≠ 0 ∧ (∀ j, j ≠ a → oc α a ⬝ᵥ ac α j = 0) ∧ ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T, NewHyperplane.Eqv W ((m + 1) * orderOf c + 1) T → ∃ l : ℂ, (∀ i, eval (oc α a) (T i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T i) = (l + Υ T) * u i) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ (∀ v ∈ ComplexParking.VT T, PARKDEGEN.mult T v = 1) ∧ Υ T ≠ 0) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ Υ T = 0) ∧
      ∀ T, PARKSTRONG.Choice W c m T → Υ T = 0 → ∃ r : ℂ, r ≠ 0 ∧ r • oc α a ∈ ComplexParking.VT T ∧
        ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) →
          (∀ y ∈ NewMultiplicity.orb W ω (r • oc α a), y ∈ ComplexParking.VT T ∧ 2 ^ (n - 1) ≤ PARKDEGEN.mult T y) ∧
          n * ((m + 1) * orderOf c) ≤ (NewMultiplicity.orb W ω (r • oc α a)).ncard ∧
          (ComplexParking.VT T).ncard + (NewMultiplicity.orb W ω (r • oc α a)).ncard * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n
```

Differences and notes:

- `hyperplane_lines` is the whole proposition in one theorem, with the number `b` of the lines. Reader: SAME for (1), (2) and (3) and for the definition of `Υ`; `v` is not normalized, which changes `Υ` by a factor that is not 0 and does not change `ℋ_v`, the lines or `b`. `lines W v` is the set of the lines `ℂ w v`.

```lean
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}
theorem hyperplane_lines (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    oc α a ≠ 0 ∧ (∀ j, j ≠ a → oc α a ⬝ᵥ ac α j = 0) ∧ ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T, NewHyperplane.Eqv W ((m + 1) * orderOf c + 1) T → ∃ l : ℂ, (∀ i, eval (oc α a) (T i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T i) = (l + Υ T) * u i) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ (∀ v ∈ ComplexParking.VT T, PARKDEGEN.mult T v = 1) ∧ Υ T ≠ 0) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ Υ T = 0) ∧
      ∀ T, PARKSTRONG.Choice W c m T → Υ T = 0 → ∃ r : ℂ, r ≠ 0 ∧ r • oc α a ∈ ComplexParking.VT T ∧
        n ≤ (lines W (oc α a)).ncard ∧
        (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) →
          (orb W ω (r • oc α a)).ncard = (lines W (oc α a)).ncard * (m + 1) * orderOf c ∧
          ∀ y ∈ orb W ω (r • oc α a), y ∈ ComplexParking.VT T ∧ 2 ^ (n - 1) ≤ PARKDEGEN.mult T y) ∧
        (ComplexParking.VT T).ncard + (lines W (oc α a)).ncard * (m + 1) * orderOf c * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n
```

- Reader: `hyperplane` has (1), (2) and the sentence after the proof, the bound with `nkh`, for every end node. It is WEAKER than (3): it has "at least `nkh`" points, and the number `b` is not in it. `LineBound.line_bound`, in the entry on the number of the lines below, has `b ≥ n`, exactly `bkh` points, the multiplicities and the bound with `bkh`, for each system `T` and each vector `x ≠ 0` with `T(x) = l x` and `dT(x) u = l u` for `u` orthogonal to `x`. By `hyperplane`, the vector `v` and each `T ∈ 𝓗_v` have these two properties. So the two theorems together have the whole proposition, and `hyperplane_lines` states them in one theorem. `few_points` STRONGER than Proposition B.1: some system has at least nkh fixed points of multiplicity at least 2^(n-1), and at most (kh+1)^n - nkh(2^(n-1)-1) fixed points.
- `oc α a` is the vector `v` of the end node `a`, and `Υ` is the linear form. The clause `T(v) = l v`, `dT(v) u = (l + Υ(T)) u` for `u` orthogonal to `v` fixes `Υ` on `𝒜`. `Choice W c m T` is "`T` is a system for `k = m + 1`", and `Eqv` is the space `𝒜`.
- (1) is the clause that some reduced system has `Υ(T) ≠ 0`; reduced means here that each fixed point has the multiplicity 1.
- `orb W ω y` is the set of the points `ω^j w y`.
- The Lean vector `oc α a` is a real multiple `r v` of the printed vector with `(v,v) = 1`. So the Lean form is `r^(kh)` times the printed one, and the hyperplane is the same.
- In Lean the number of the elements of an infinite set is 0. The set `V^T` is finite for a system (Section 8 of the paper), so the bound has its printed meaning. The finite dimension of `C[V]/(T - id)` is a part of the theorem for Lemma 8.6.
- `few_points` does not name the end node. It is Proposition B.1 with a bound for the number of the fixed points.
- Reader: `hyperplane_count` is `hyperplane` with the number of the points `ω^j w y` in the bound. It is WEAKER than (3), because that this number is `bkh` with `b ≥ n` is not in it; `line_bound` has it.

## Text after the proof of Proposition B.3: a component of the set of the nonreduced systems

Printed text:

> The hyperplane $\mathcal H_v$ also gives a component of the set of nonreduced systems. Let $\mathcal S \subset \mathcal A$ be the set of systems. It is Zariski open, because its complement is the image of the closed set of all pairs $(T,[x]) \in \mathcal A \times \mathbb P(V)$ with $T(x) = 0$. By Theorem 8.7 the nonreduced systems form a proper closed subset of $\mathcal S$, so all its irreducible components have dimension less than $\dim\mathcal A$. By (1) to (3) the set $\mathcal H_v \cap \mathcal S$ consists of nonreduced systems, and it is a non-empty open subset of a hyperplane, so it is irreducible of dimension $\dim\mathcal A - 1$. It is also closed in $\mathcal S$. Therefore $\mathcal H_v \cap \mathcal S$ is an irreducible component of the set of nonreduced systems.

Status: proved. Lean: `StrongParking.GapComponent.component` (file `Remarks/NonReducedComponent.lean`), `StrongParking.ComponentDimension.nonreduced_dim`, `StrongParking.ComponentDimension.component_dim` (file `Remarks/NonReducedDimension.lean`).

Formal text:

```lean
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
def Irr (Z : Set E) : Prop := Z.Nonempty ∧ ∀ f ∈ PolyFun E, ∀ g ∈ PolyFun E, (∀ z ∈ Z, f z * g z = 0) → (∀ z ∈ Z, f z = 0) ∨ ∀ z ∈ Z, g z = 0
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}
def Sy (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (D : ℕ) : Set (HomW W D) := {T | ∀ x : Fin n → ℂ, (∀ i, eval x (T.1 i) = 0) → x = 0}
theorem component (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T : HomW W ((m + 1) * orderOf c + 1), ∃ l : ℂ, (∀ i, eval (oc α a) (T.1 i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T.1 i) = (l + Υ T.1) * u i) ∧
      (∃ T : HomW W ((m + 1) * orderOf c + 1), Υ T.1 ≠ 0) ∧
      ZOpen (Sy W ((m + 1) * orderOf c + 1)) ∧ ZOpen (RR W ((m + 1) * orderOf c + 1)) ∧ (RR W ((m + 1) * orderOf c + 1)).Nonempty ∧
      RR W ((m + 1) * orderOf c + 1) ⊆ Sy W ((m + 1) * orderOf c + 1) ∧
      {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} ⊆ Sy W ((m + 1) * orderOf c + 1) \ RR W ((m + 1) * orderOf c + 1) ∧
      Irr {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} ∧
      ∀ Z : Set (HomW W ((m + 1) * orderOf c + 1)), Irr Z → Z ⊆ Sy W ((m + 1) * orderOf c + 1) \ RR W ((m + 1) * orderOf c + 1) →
        {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} ⊆ Z → Z = {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0}
```

Differences and notes:

- `nonreduced_dim` has "it is Zariski open" and the sentence that begins with "By Theorem 8.7", and `component_dim` has the last three sentences. Reader: SAME for each of the two, for every `n ≥ 1` in the first one. Dimension is `zdim`, the greatest length of a chain of irreducible closed subsets in the Zariski topology; that the dimension of `𝒜` in this sense is the dimension of the vector space is a clause. "Dimension `dim 𝒜 - 1`" is stated as "the dimension plus one is `dim 𝒜`".

```lean
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
def Zar (E : Type*) : Type _ := E
def zar (Z : Set E) : Set (Zar E) := Z
noncomputable def zdim (Z : Set E) : WithBot ℕ∞ := topologicalKrullDim (zar Z)
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}
def NonRed (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (D : ℕ) : Set (HomW W D) := Sy W D \ RR W D
theorem nonreduced_dim [NeZero n] (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ) :
    IsOpen (zar (Sy W ((m + 1) * orderOf c + 1))) ∧
    NonRed W ((m + 1) * orderOf c + 1) ⊂ Sy W ((m + 1) * orderOf c + 1) ∧
    IsClosed (Subtype.val ⁻¹' zar (NonRed W ((m + 1) * orderOf c + 1)) : Set (zar (Sy W ((m + 1) * orderOf c + 1)))) ∧
    zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) = finrank ℂ (HomW W ((m + 1) * orderOf c + 1)) ∧
    zdim (NonRed W ((m + 1) * orderOf c + 1)) < zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) ∧
    ∀ Z ∈ irreducibleComponents (zar (NonRed W ((m + 1) * orderOf c + 1))),
      topologicalKrullDim Z < zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1)))
theorem component_dim (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T : HomW W ((m + 1) * orderOf c + 1), ∃ l : ℂ, (∀ i, eval (oc α a) (T.1 i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T.1 i) = (l + Υ T.1) * u i) ∧
      (∃ T : HomW W ((m + 1) * orderOf c + 1), Υ T.1 ≠ 0) ∧
      IsOpen (zar (Sy W ((m + 1) * orderOf c + 1))) ∧
      {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} ⊆ NonRed W ((m + 1) * orderOf c + 1) ∧
      {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0}.Nonempty ∧
      IsIrreducible (zar {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0}) ∧
      zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) = finrank ℂ (HomW W ((m + 1) * orderOf c + 1)) ∧
      zdim {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} + 1 = zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) ∧
      IsClosed (Subtype.val ⁻¹' zar {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} : Set (zar (Sy W ((m + 1) * orderOf c + 1)))) ∧
      (Subtype.val ⁻¹' zar {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} : Set (zar (NonRed W ((m + 1) * orderOf c + 1)))) ∈
        irreducibleComponents (zar (NonRed W ((m + 1) * orderOf c + 1)))
```

- The open sets of the topology of `Zar E` are the sets `ZOpen`. The reason that the print gives for the openness of `𝒮` ("because its complement is the image of the closed set of all pairs") is not stated.
- Reader: SAME for the conclusion: `𝓗_v ∩ 𝒮` is an irreducible component of the set of the nonreduced systems. The steps "`𝒮` is Zariski open", "the nonreduced systems are a proper closed subset of `𝒮`" and "`𝓗_v ∩ 𝒮` consists of nonreduced systems, is not empty and is irreducible" are in it too. WEAKER for the whole paragraph: the two sentences on dimensions (less than `dim 𝒜`, and `dim 𝒜 - 1`) are not in it; `nonreduced_dim` and `component_dim` have them. In their place it says that `Υ` is not 0 on `𝒜`.
- "Irreducible component" is stated as: a maximal irreducible subset. `Irr` is irreducibility for the Zariski topology, written with polynomial functions; it contains "not empty".
- `Sy W D` is `𝒮`, `RR W D` is the set of the reduced systems, `HomW W D` is `𝒜`, and `ZOpen` is Zariski open.


# Claims in the text without a number

Each entry has the printed passage, the Lean statements, the verdict of the reader for each theorem and the differences. Data that several statements share is written once, where it is first used.

## Text after Theorem 1.1: a constant factor of the system

Printed text:

> Up to a constant factor, the bijection in (2) is explicit for one system only, the map $\Theta$ of Section 1.4. There the monodromy gives the parking function of a fixed point. A constant factor in the system only multiplies all fixed points by one number.

Status: proved for the last sentence; of the first sentence only the words on the constant factor have a theorem. Lean: `StrongParking.TextConstantFactor.constant_factor` (file `Remarks/TextConstantFactor.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
theorem constant_factor {c : W} (hW : NCCount.IsFinIrrRefl W) (m : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PaperP.IsSys W ((m + 1) * orderOf c + 1) T)
    {a : ℂ} (ha : a ≠ 0) :
    PaperP.IsSys W ((m + 1) * orderOf c + 1) (a • T) ∧
    (∃ b : ℂ, b ^ ((m + 1) * orderOf c) = a⁻¹) ∧
    ∀ b : ℂ, b ^ ((m + 1) * orderOf c) = a⁻¹ →
      b ≠ 0 ∧ VT (a • T) = (fun x => b • x) '' VT T ∧ (PaperP.Reduced (a • T) ↔ PaperP.Reduced T) ∧
      ∀ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W),
        (Set.BijOn Φ (VT T) (C86.RPark W c (m + 1)) ∧ (∀ w : W, ∀ x ∈ VT T, Φ (C86.cM W w *ᵥ x) = PaperP.lact w (Φ x)) ∧
          ∀ x ∈ VT T, Φ (PaperP.omR c m • x) = PaperP.rot c (Φ x)) →
        (Set.BijOn (fun x => Φ (b⁻¹ • x)) (VT (a • T)) (C86.RPark W c (m + 1)) ∧
          (∀ w : W, ∀ x ∈ VT (a • T), Φ (b⁻¹ • (C86.cM W w *ᵥ x)) = PaperP.lact w (Φ (b⁻¹ • x))) ∧
          ∀ x ∈ VT (a • T), Φ (b⁻¹ • (PaperP.omR c m • x)) = PaperP.rot c (Φ (b⁻¹ • x)))
```

Differences and notes:

- Reader: FAITHFUL ON A SMALLER SCOPE than the printed text. The last sentence is there in full, for real groups: the fixed points of `aT` are the fixed points of `T`, multiplied by `b`, for each `b` with `b^(kh) = 1/a`. Of the first sentence the theorem has only that a bijection for `T` gives one for `aT`.
- NOT STATED: "explicit for one system only". This says what the paper does; it is not a mathematical claim. Complex groups with (D) are not covered; the printed text belongs to Theorem 1.1, which is for real groups.
- `aT` is reduced if and only if `T` is reduced; this clause is more than the print.

## Abstract, and the text after Theorem 1.2: one system

Printed text:

> [...] We prove, without the classification, that a map has this match exactly when each fixed point has multiplicity one, which Rhoades proved generic.
>
> [...]
>
> if there is a bijection $V^T \to \mathrm{Park}_c(k)$, then $T$ has $(kh+1)^n$ fixed points, so $T$ is reduced; the converse is Theorem 1.1(2).

Status: proved. Lean: `StrongParking.TextIntro.one_system`, `StrongParking.TextIntro.one_system_duality` (file `Remarks/TextIntro.lean`).

Formal text:

```lean
theorem one_system {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : PaperP.IsSys W ((m + 1) * orderOf c + 1) T) :
    (IsoR c m T ↔ ∀ v ∈ VT T, PARKDEGEN.mult T v = 1) ∧ (IsoR c m T ↔ Reduced T) ∧
      (IsoR c m T ↔ (VT T).ncard = ((m + 1) * orderOf c + 1) ^ n)
```

Formal text:

```lean
theorem one_system_duality {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ} (S : DualData W d ds h) (m : ℕ)
    {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : Galois.IsEig c (ω ^ (-((m + 1 : ℕ) : ℤ))))
    {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PARKDEGEN.IsSystem W ((m + 1) * h + 1) T) :
    (Iso c m ω T ↔ ∀ v ∈ VT T, PARKDEGEN.mult T v = 1) ∧ (Iso c m ω T ↔ Printed.IsRed T)
```

Differences and notes:

- That a generic map has this property is Theorem 1.2(1). That Rhoades proved it is a credit, and that the proof does not use the classification is a remark on the proof; no Lean theorem states these two. The passages that are left out are in the entries on Theorem 1.2 and Example 2.1.
- Reader: `one_system` SAME. `one_system_duality` STRONGER: all complex W with (D), all such c and all primitive omega. The number of the fixed points is only in one_system.
- `one_system` has the four conditions for one system of a real group: there is a bijection, all multiplicities are 1, the system is reduced, there are `(kh+1)^n` fixed points. The bijection of the theorem commutes with `W` and with the rotation.

## Text after Theorem 1.2: the group of smallest rank and order

Printed text:

> For $k = 1$ the group of smallest rank and order for which the Strong Conjecture fails is $W = S_4$. Example 2.1 gives a system for this group with $77$ fixed points instead of $125$.

Status: proved. Lean: `StrongParking.TextSmallest.smallest_group`, `StrongParking.TextIntro.smallest_failure`, `StrongParking.TextSFour.s_four_unique`, `StrongParking.TextSFour.s_four_only`, `StrongParking.ExampleS4.example_rank_three` (files `Remarks/TextSmallest.lean`, `Remarks/TextIntro.lean`, `Remarks/TextSFour.lean`, `ExampleS4.lean`).

Formal text:

```lean
def Strong {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (c : W) : Prop :=
  ∀ T, IsSys W (orderOf c + 1) T → IsoR c 0 T
```

Formal text:

```lean
theorem smallest_group :
    (∀ W : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)), NCCount.IsFinIrrRefl W → 24 ≤ Nat.card W) ∧
    (∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c →
      ¬ Strong c → 3 ≤ n ∧ 24 ≤ Nat.card W) ∧
    (NCCount.IsFinIrrRefl W4 ∧ Nonempty (W4 ≃* Equiv.Perm (Fin 4)) ∧ Nat.card W4 = 24 ∧ (∃ c, NCCount.IsCoxeterElt W4 c) ∧
      ∀ c, NCCount.IsCoxeterElt W4 c → ¬ Strong c ∧
        IsSys W4 (orderOf c + 1) Tex ∧ (VT Tex).ncard = 77 ∧ (C86.RPark W4 c 1).ncard = 125 ∧ ¬ IsoR c 0 Tex) ∧
    ∀ W : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)), NCCount.IsFinIrrRefl W → Nat.card W ≤ 24 →
      Nat.card W = 24 ∧ (∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), W = W4.map (MulAut.conj φ).toMonoidHom) ∧
      Nonempty (W ≃* Equiv.Perm (Fin 4)) ∧ (∃ c, NCCount.IsCoxeterElt W c) ∧ ∀ c, NCCount.IsCoxeterElt W c → ¬ Strong c
```

Formal text:

```lean
theorem smallest_failure :
    (∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c →
      (¬ ∀ T, PaperP.IsSys W ((0 + 1) * orderOf c + 1) T → IsoR c 0 T) → 3 ≤ n ∧ 24 ≤ Nat.card W) ∧
    NCCount.IsFinIrrRefl PARKSTRONG.W4 ∧ Nonempty (Equiv.Perm (Fin 4) ≃* PARKSTRONG.W4) ∧ Nat.card PARKSTRONG.W4 = 24 ∧ (∃ c, NCCount.IsCoxeterElt PARKSTRONG.W4 c) ∧
      ∀ c, NCCount.IsCoxeterElt PARKSTRONG.W4 c → ¬ ∀ T, PaperP.IsSys PARKSTRONG.W4 ((0 + 1) * orderOf c + 1) T → IsoR c 0 T
```

Formal text:

```lean
variable {W : Subgroup (E3 ≃ₗᵢ[ℝ] E3)}
theorem s_four_unique {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h24 : Nat.card W = 24) :
    (∃ φ : E3 ≃ₗᵢ[ℝ] E3, W = PARKSTRONG.W4.map (MulAut.conj φ).toMonoidHom) ∧ Nonempty (W ≃* Equiv.Perm (Fin 4))
```

Formal text:

```lean
variable {W : Subgroup (E3 ≃ₗᵢ[ℝ] E3)}
theorem s_four_only (hW : NCCount.IsFinIrrRefl W) (h24 : Nat.card W = 24) :
    (∃ φ : E3 ≃ₗᵢ[ℝ] E3, W = PARKSTRONG.W4.map (MulAut.conj φ).toMonoidHom) ∧ Nonempty (W ≃* Equiv.Perm (Fin 4))
```

Differences and notes:

- Reader: `smallest_group` STRONGER: it gives the first sentence, and the numbers 77 and 125 of the second one; it adds that a group of rank 3 with at most 24 elements is `W4` up to an isometry, and that the strong form fails for each Coxeter element. The multiplicities of Example 2.1 are not in it. `smallest_failure` WEAKER. Missing: that S_4 is the only such group of rank 3 and order 24. `s_four_unique` WEAKER. Missing: that no group of rank 3 has fewer than 24 elements, and that the strong form fails for S_4. `s_four_only` WEAKER, with the same missing parts.
- `smallest_failure`: if the strong form fails for `(W, 1)`, then `n ≥ 3` and `|W| ≥ 24`; it fails for the group `W4`, which has rank 3 and order 24. `s_four_only`: a finite irreducible reflection group of rank 3 and order 24 is the image of `W4` under an isometry, and it is isomorphic to `S_4`.
- "Smallest rank and order" is read as: both numbers are the least possible ones, and one group has both. `smallest_group` has (1) no group of rank 3 has fewer than 24 elements; (2) a failure for `k = 1` has `n ≥ 3` and `|W| ≥ 24`; (3) the failure for `W4`, of rank 3 and order 24; (4) `W4` is the only group of rank 3 with at most 24 elements, up to an isometry.
- The other three theorems have parts of the sentence.
- `ExampleS4.example_rank_three` (the example with 77 fixed points) has its statement in the entry of Example 2.1.

## Section 1.3: a group with (D) is generated by n reflections

Printed text:

> Bessis calls the groups with (D) *duality groups*. An irreducible reflection group of rank $n$ is *well-generated* if it is generated by $n$ reflections. Every duality group is well-generated, and the proof of Lemma A.2 shows this without the classification.

Status: proved. Lean: `StrongParking.GapGenerated.n_reflections` (file `Remarks/GeneratedByNReflections.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem n_reflections (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) :
    ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ Subgroup.closure (Set.range t) = ⊤
```

Differences and notes:

- Reader: SAME, for the statement that a group with (D) is generated by `n` reflections. The first two sentences of the print are definitions.
- The next sentence of the print, the converse, is a citation and is not stated.

## Text after Theorem 1.5: the two rotations

Printed text:

> The second rotation on $\mathrm{NC}^{(k)}$ is the first rotation on the tuples of $\mathrm{NC}^{(k+1)}$ with $v_0 = 1$.

Status: proved. Lean: `StrongParking.TextPassages.chains_one` (file `Remarks/TextPassages.lean`).

Formal text:

```lean
theorem chains_one {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (c : W) (k : ℕ) :
    (∀ v : Fin (k + 1) → W, v ∈ Sieve.NC c k ↔ (Fin.cons 1 v : Fin (k + 2) → W) ∈ Sieve.NC c (k + 1)) ∧
    Set.BijOn (fun v : Fin (k + 1) → W => (Fin.cons 1 v : Fin (k + 2) → W)) (Sieve.NC c k) {u | u ∈ Sieve.NC c (k + 1) ∧ u 0 = 1} ∧
    ∀ v : Fin (k + 1) → W, Sieve.rotG c (Fin.cons 1 v : Fin (k + 2) → W) = Fin.cons 1 (Sieve.rotH c v)
```

Differences and notes:

- Reader: `chains_one` STRONGER: any subgroup W and any c in W.

## Text after Theorem 1.7: which parking functions lie over a point

Printed text:

> For $H = 1$ this is the statement on the multiplicities in Theorem 1.2(2). The theorem determines the set over $v$ up to isomorphism. For $v \ne 0$ it does not determine which parking functions these are: another choice of the isomorphism gives a different set over the same point, as the text after Corollary 8.9 shows.

Status: proved. Lean: `StrongParking.TextWhichParking.not_determined` (file `Remarks/TextWhichParking.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
structure IsMap (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop where
  maps : Set.MapsTo Φ (C86.RPark W c (m + 1)) (VT T)
  onto : Set.SurjOn Φ (C86.RPark W c (m + 1)) (VT T)
  act : ∀ w : W, ∀ a ∈ C86.RPark W c (m + 1), Φ (lact w a) = C86.cM W w *ᵥ Φ a
  turn : ∀ a ∈ C86.RPark W c (m + 1), Φ (rot c a) = omR c m • Φ a
  mult : ∀ v ∈ VT T, {a | a ∈ C86.RPark W c (m + 1) ∧ Φ a = v}.ncard = PARKDEGEN.mult T v
def Fib (c : W) (m : ℕ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) (v : Fin n → ℂ) : Set (Set W × (Fin (m + 2) → W)) := {a | a ∈ C86.RPark W c (m + 1) ∧ Φ a = v}
theorem not_determined (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → ∃ Φ, IsMap c m T Φ) ∧
    (∀ T Φ, IsMap c m T Φ → IsMap c m T (Φ ∘ rot c) ∧ ∀ v ∈ VT T,
      Set.BijOn (rot c) (Fib c m (Φ ∘ rot c) v) (Fib c m Φ v) ∧
      (∀ H : Set (W × ℤ), {a | a ∈ Fib c m (Φ ∘ rot c) v ∧ ∀ p ∈ H, lact p.1 ((rot c ^ p.2) a) = a}.ncard = {a | a ∈ Fib c m Φ v ∧ ∀ p ∈ H, lact p.1 ((rot c ^ p.2) a) = a}.ncard) ∧
      (v ≠ 0 → (Fib c m Φ v).Nonempty ∧ (Fib c m (Φ ∘ rot c) v).Nonempty ∧ Disjoint (Fib c m Φ v) (Fib c m (Φ ∘ rot c) v))) ∧
    ∃ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T ∧ ∃ v ∈ VT T, v ≠ 0
```

Differences and notes:

- Reader: `not_determined` SAME, for the sentence read as "in general they do not determine". It is not true for each v: v = 0 is a fixed point of multiplicity 1, W fixes the one parking function over it, and this one has v_0 = c and all other v_i = 1. The theorem has the claim for each v other than 0. It uses the set of the tuples whose lengths have the sum l(c); the paper has the sum n, and l(c) = n by Theorem 3.1.
- `IsMap c m T Φ` is: `Φ` sends the parking functions onto the fixed points, commutes with both actions, and has as many parking functions over a point as its multiplicity. For each such `Φ` the map `Φ ∘ rot` has the same properties, the sets over a point have the same numbers of fixed elements for all subsets of `W × ℤ`, and the two sets have no common element if `v ≠ 0`.
- The reader made the comparison with an earlier wording of the same sentence: "They do not determine which parking functions these are."
- The first two printed sentences are parts of Theorem 1.2(2) and of Theorem 1.7. The next sentence of the print, on the four parking functions over a multiple fixed point, is in the entry on Example 2.1.

## Section 1.7: the vector of an end node

Printed text:

> Let $v \ne 0$ be a real vector that is orthogonal to all simple roots except the one of an end node of the Coxeter diagram. For every equivariant map $T$ the vector $T(v)$ is a multiple $\lambda v$ of $v$, and $dT(v)$ is a scalar $\mu$ on the orthogonal complement of $v$.
>
> [...]
>
> The numbers $\lambda$ and $\mu$ depend linearly on $T$, and one linear equation on $T$ is enough.
>
> [...]
>
> If $T$ is a system of degree $kh+1$ with $\mu = \lambda$, then a multiple of $v$ is a fixed point of $T$ at which $1$ is an eigenvalue of the differential.

Status: proved. Lean: `StrongParking.TextEndNode.scalars_exist`, `StrongParking.TextEndNode.scalars_linear`, `StrongParking.TextEndNode.end_node_exists`, `StrongParking.TextRecord.record_exists`, `StrongParking.TextRecord.end_node_every`, `StrongParking.TextIntro.end_node_fixed` (files `Remarks/TextEndNode.lean`, `Remarks/TextRecord.lean`, `Remarks/TextIntro.lean`).

Formal text:

```lean
noncomputable def cv (v : EuclideanSpace ℝ (Fin n)) : Fin n → ℂ := fun i => ((v i : ℝ) : ℂ)
```

Formal text:

```lean
structure EndNode (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Fin n → W) (a t : Fin n) (v : EuclideanSpace ℝ (Fin n)) : Prop where
  group : NCCount.IsFinIrrRefl W
  roots : NCL.Sys W α s
  ne : a ≠ t
  only : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0
  norm : ⟪v, v⟫ = 1
  orth : ∀ j, j ≠ a → ⟪α j, v⟫ = 0
```

Formal text:

```lean
def Equivar (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (w : W) (x : Fin n → ℂ), (fun i => eval (NCL.cmat w.1 *ᵥ x) (T i)) = NCL.cmat w.1 *ᵥ fun i => eval x (T i)
```

Formal text:

```lean
def Scalars (x : Fin n → ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (l m : ℂ) : Prop :=
  (fun i => eval x (T i)) = l • x ∧ ∀ u : Fin n → ℂ, x ⬝ᵥ u = 0 → Printed.dT T x *ᵥ u = m • u
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem scalars_exist (H : EndNode W α s a t v) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : Equivar W T) : ∃ l m, Scalars (cv v) T l m
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem scalars_linear (H : EndNode W α s a t v) :
    ∃ L M : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ, ∀ T, Equivar W T →
      Scalars (cv v) T (L T) (M T) ∧ ∀ l m, Scalars (cv v) T l m → l = L T ∧ m = M T
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem end_node_exists (hW : NCCount.IsFinIrrRefl W) (hs : NCL.Sys W α s) (hn : 3 ≤ n) : ∃ a t v, EndNode W α s a t v
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
theorem record_exists (hW : NCCount.IsFinIrrRefl W) (h1W : W ≠ ⊥) [Fintype W] :
    (∃ (α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin n → W), NCL.Sys W α s) ∧ (∃ c : W, NCCount.IsCoxeterElt W c) ∧
    ∀ c : W, NCCount.IsCoxeterElt W c → ∃ D : NCL.Dat (Fin n) W, D.c = c ∧ D.ρ = NCL.matH W ∧ D.h = orderOf c
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
theorem end_node_every (hW : NCCount.IsFinIrrRefl W) (hn : 3 ≤ n) :
    ∃ α s a t v, TextEndNode.EndNode W α s a t v ∧ ∃ L M : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ, ∀ T, TextEndNode.Equivar W T →
      TextEndNode.Scalars (TextEndNode.cv v) T (L T) (M T)
```

Formal text:

```lean
theorem end_node_fixed {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous N)
    (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) {v : Fin n → ℂ} (hv : v ≠ 0) {l : ℂ} (hl : (fun i => eval v (T i)) = l • v)
    (hd : ∀ u : Fin n → ℂ, v ⬝ᵥ u = 0 → Printed.dT T v *ᵥ u = l • u) :
    ∃ a : ℂ, a ≠ 0 ∧ a • v ∈ Printed.FixT T ∧ ∃ u : Fin n → ℂ, u ≠ 0 ∧ v ⬝ᵥ u = 0 ∧ Printed.dT T (a • v) *ᵥ u = u
```

Differences and notes:

- Reader: `scalars_exist` SAME. `scalars_linear` SAME. `end_node_exists` SAME. The clause "the diagram is a tree" is not in it; it is `diagram_tree`, in the entry on Section B.2. `record_exists` DIFFERENT: it has no printed counterpart. It says that the data that other theorems on the end node assume exist for each W. `end_node_every` WEAKER. Missing: any end node; it gives the two linear forms for some end node. TextEndNode.scalars_linear has any end node. `end_node_fixed` STRONGER: no group is needed, and the degree is any N >= 2.
- The vector `v` has the length 1, as in Appendix B; the print has any `v` other than 0. `T` need not be homogeneous.
- `NCL.Dat` is a record of data of `W` (basic invariants, a Coxeter element, a regular eigenvector) that some library theorems assume. `record_exists` says that it exists for each `W`, so these theorems have no hidden hypothesis.

## Text after Example 2.1: the second system

Printed text:

> With the coefficient $1$ in place of $2$ we get the map $(x^5+xy^2z^2,\ y^5+yx^2z^2,\ z^5+zx^2y^2)$. It is also a system, and it also has exactly $77$ fixed points, but with other multiplicities: $53$ points are simple, and $24$ points have multiplicity three. (This is case (2) of Proposition 2.2.) The $24$ points are those with exactly one coordinate $0$ for which the squares of the other two coordinates are equal. We look at one of them, $(0,1,1)$. Near this point the last two equations give $(Y-Z)(Y+Z-X) = 0$ with $X = x^2$, $Y = y^2$, $Z = z^2$, and $Y+Z-X$ is not $0$, so $Y = Z$. The remaining equations are $Y^2 + XY = 1$ and $x(X^2+Y^2-1) = xX(X-Y) = 0$. As $X - Y$ is not $0$ at the point, the local ring is $\mathbb C[x]/(x^3)$.
>
> The two systems have the same fixed points with $xyz = 0$. Their fixed points with $xyz \ne 0$ satisfy $x^2 = y^2 = z^2$ and $3x^4 = 1$ for the coefficient $2$, and $2x^4 = 1$ for the coefficient $1$, so they differ by a factor $\lambda$ with $\lambda^4 = 3/2$. Hence the two sets of fixed points are isomorphic, with the actions of $W$ and of multiplication by $\omega$. But no isomorphism preserves the multiplicities. So the multiplicities are not determined by the set of fixed points with its group action.

Status: proved. Lean: `StrongParking.NewSecond.second` (file `Remarks/SecondSystemS4.lean`), with `StrongParking.GapSecond.local_ring`, `StrongParking.GapSecond.sets_isomorphic` and `StrongParking.GapSecond.not_determined` (file `Remarks/SecondSystemLocalRing.lean`).

Formal text:

```lean
noncomputable def T1 : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![X 0 ^ 5 + X 0 * X 1 ^ 2 * X 2 ^ 2, X 1 ^ 5 + X 1 * X 0 ^ 2 * X 2 ^ 2, X 2 ^ 5 + X 2 * X 0 ^ 2 * X 1 ^ 2]
def Bad (x : Fin 3 → ℂ) : Prop := ∃ i : Fin 3, x i = 0 ∧ x (i + 1) ≠ 0 ∧ x (i + 2) ^ 2 = x (i + 1) ^ 2
theorem second :
    (∀ x y z : ℂ, (fun i => eval ![x, y, z] (T1 i)) = ![x ^ 5 + x * y ^ 2 * z ^ 2, y ^ 5 + y * x ^ 2 * z ^ 2, z ^ 5 + z * x ^ 2 * y ^ 2]) ∧
    IsSystem (P6R95.cx W4) 5 T1 ∧ (VT T1).ncard = 77 ∧
    {x | x ∈ VT T1 ∧ Bad x}.ncard = 24 ∧ (∀ x ∈ VT T1, Bad x → mult T1 x = 3) ∧
    {x | x ∈ VT T1 ∧ ¬ Bad x}.ncard = 53 ∧ (∀ x ∈ VT T1, ¬ Bad x → mult T1 x = 1) ∧
    (∀ x : Fin 3 → ℂ, (∃ i, x i = 0) → (x ∈ VT T1 ↔ x ∈ VT Tex)) ∧
    ∃ r : ℂ, r ≠ 0 ∧ ∀ x : Fin 3 → ℂ, (∀ i, x i ≠ 0) → (x ∈ VT T1 ↔ r • x ∈ VT Tex)
abbrev A3 : Type := Polynomial ℂ ⧸ Ideal.span {(Polynomial.X ^ 3 : Polynomial ℂ)}
noncomputable def tt : A3 := Ideal.Quotient.mk _ Polynomial.X
theorem local_ring {x : Fin 3 → ℂ} (hx : x ∈ VT T1) {i : Fin 3} (h0 : x i = 0) (h1 : x (i + 1) ≠ 0) (h2 : x (i + 2) ^ 2 = x (i + 1) ^ 2) :
    ∃ e : Localization (denom T1 x) ≃ₐ[ℂ] A3, e (algebraMap _ _ (Ideal.Quotient.mk (PARKSTRONG.pideal T1) (X i))) = tt
theorem sets_isomorphic : ∃ e : (Fin 3 → ℂ) → Fin 3 → ℂ, Set.BijOn e (VT T1) (VT Tex) ∧ (∀ (w : W4) (x : Fin 3 → ℂ), e (C86.cM W4 w *ᵥ x) = C86.cM W4 w *ᵥ e x) ∧
    ∀ x : Fin 3 → ℂ, e (Complex.exp (2 * Real.pi * Complex.I / 4) • x) = Complex.exp (2 * Real.pi * Complex.I / 4) • e x
theorem not_determined (e : (Fin 3 → ℂ) → Fin 3 → ℂ) (he : Set.BijOn e (VT T1) (VT Tex)) : ∃ x ∈ VT T1, mult T1 x ≠ mult Tex (e x)
```

Differences and notes:

- Reader: `second` WEAKER alone. Missing: the local ring `ℂ[x]/(x^3)`, which is `local_ring` (at all 24 points); the isomorphism of the two sets of fixed points with the actions, which is `sets_isomorphic`; that no isomorphism preserves the multiplicities, which is `not_determined` (for every bijection); and the equations `x^2 = y^2 = z^2`, `2x^4 = 1` for the coefficient 1, which are the auxiliary theorem `NewSecond.fixed_ne`. For the coefficient 2 these equations are in `ExampleS4.example_rank_three`. All together have the text. The value `λ^4 = 3/2` is not a clause of its own; it follows from the two equations.
- Reader, for the three others, each for its own sentence: `local_ring` STRONGER (all 24 points), `sets_isomorphic` SAME, `not_determined` STRONGER (every bijection).
- `T1` is the map with the coefficient 1, `Tex` is the system of Example 2.1, and `W4` is the group of the example.
- `Bad x` says that one coordinate is 0, that the next one is not 0, and that the squares of the two others are equal. So exactly one coordinate is 0.
- That the fixed points of the two systems with no coordinate 0 differ by a common factor is the last clause; the factor is `r`.

## End of Section 2: a fixed point on a line

Printed text:

> For a general system the multiplicity one on the line still says something: for each map $\Phi$ constructed in the proof of Theorem 8.8 it singles out one parking function over the point. Indeed, let $v \ne 0$ be a fixed point on such a line, and let $H$ be the stabilizer of $v$ in $W$. Then $V^H$ is the line, and $v$ is simple there. So by Corollary 8.9 exactly one of the parking functions over $v$ is fixed by $H$.

("Such a line" is in the print a line that is an intersection of mirrors.)

Status: proved. Lean: `StrongParking.TextLinePoint.line_point`, `StrongParking.TextLinePoint.line_point_real` (file `Remarks/TextLinePoint.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem line_point (hW : IsCRG W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T)
    (R : Set W) {v : Fin n → ℂ} (hv : v ∈ VT T) (hv0 : v ≠ 0) (hline : ∀ x : Fin n → ℂ, (∀ r ∈ R, mat r *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v) :
    (∀ x : Fin n → ℂ, (∀ w : W, mat w *ᵥ v = v → mat w *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v) ∧
    (∀ z : ℂ, (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ (z • v) = z • v → z • v = 0) ∧
    (∃ Φ, IsProofMap c m h ω T Φ) ∧
    ∀ Φ, IsProofMap c m h ω T Φ → ∃! a, a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ w : W, mat w *ᵥ v = v → Ract w a = a
```

Formal text:

```lean
variable {n : ℕ}
theorem line_point_real {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ)
    {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem (P6R95.cx W) ((m + 1) * orderOf c + 1) T)
    (R : Set (P6R95.cx W)) {v : Fin n → ℂ} (hv : v ∈ VT T) (hv0 : v ≠ 0) (hline : ∀ x : Fin n → ℂ, (∀ r ∈ R, mat r *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v) :
    (∀ x : Fin n → ℂ, (∀ w : P6R95.cx W, mat w *ᵥ v = v → mat w *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v) ∧
    (∀ z : ℂ, (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ (z • v) = z • v → z • v = 0) ∧
    (∃ Φ, IsProofMap (HXP6R95Aux.e W c) m (orderOf c) (PaperP.omR c m) T Φ) ∧
    ∀ Φ, IsProofMap (HXP6R95Aux.e W c) m (orderOf c) (PaperP.omR c m) T Φ →
      ∃! a, a ∈ LPark (HXP6R95Aux.e W c) (m + 1) ∧ Φ a = v ∧ ∀ w : P6R95.cx W, mat w *ᵥ v = v → Ract w a = a
```

Differences and notes:

- Reader: `line_point` FAITHFUL, for each group with (D). `line_point_real` FAITHFUL, for each real group and each Coxeter element, without the hypothesis (D).
- `R` is a set of elements of `W` whose common fixed space is the line `ℂv`. For the print, `R` is the set of the reflections in the mirrors through the line. The theorem does not need that the elements of `R` are reflections.
- "`v` is simple there" is the second clause: the differential of `T` at `v` has no fixed vector on the line except 0.
- "Over `v`" is `Φ a = v`, for a map `Φ` of the proof of Theorem 8.8 (`IsProofMap`). Such maps exist (third clause), and the last clause holds for each of them. `T` need not be reduced, and `k` is any number `≥ 1`.
- The next printed sentence, "In the example this is the one that $S_3$ fixes", is `StrongParking.example_marks`, in the entry on Example 2.1.

## Section 3.1: the rank inequality and the quotient map

Printed text:

> As $1 - ww' = (1-w) + w(1-w')$,
>
> $$\operatorname{rk}(1-ww') \le \operatorname{rk}(1-w) + \operatorname{rk}(1-w'), \qquad \operatorname{rk}(1-w) \le \ell(w) .$$
>
> [...]
>
> The map
>
> $$\pi = (f_1, \ldots, f_n) \colon V \to \mathbb C^n$$
>
> is finite and onto, and its fibres are the $W$-orbits, so $\pi$ is proper and open.

Status: proved. Lean: `StrongParking.TextSection3.subadd`, `StrongParking.TextSection3.quotient_map` (file `Remarks/TextSection3.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem subadd : (∀ w w' : W, (1 - mat (w * w')).rank ≤ (1 - mat w).rank + (1 - mat w').rank) ∧ ∀ w : W, ((1 - mat w).rank : ℕ∞) ≤ rlen w
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem quotient_map (hW : IsCRG W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) :
    IsFinMap f ∧ Function.Surjective (Pm f) ∧ (∀ x y, Pm f x = Pm f y ↔ ∃ w : W, mat w *ᵥ x = y) ∧ IsProperMap (Pm f) ∧ IsOpenMap (Pm f)
```

Differences and notes:

- Reader: `subadd` SAME. `quotient_map` SAME.
- `rlen w` is the reflection length; it is infinite if `w` is no product of reflections. "Finite" is: `ℂ[V]` is a finite module over the polynomial ring.

## Section 3.2: systems and systems of parameters

Printed text:

> Then $T$ is a system if and only if the $\theta_i$ form a homogeneous system of parameters of degree $kh+1$ and the linear map $x_i \mapsto \theta_i$ commutes with $W$. The set $V^T$ is the common zero set of the polynomials $\theta_i - x_i$, and by the Jacobian criterion $T$ is reduced if and only if these polynomials generate a radical ideal.

Status: proved. Lean: `StrongParking.TextSection3.system_iff` (file `Remarks/TextSection3.lean`).

Formal text:

```lean
def Commutes (W : Subgroup (GL (Fin n) ℂ)) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (w : W) (l : Fin n → ℂ), aeval T (act w (lin l)) = act w (aeval T (lin l))
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem system_iff (T : Fin n → MvPolynomial (Fin n) ℂ) {N : ℕ} (hN : 2 ≤ N) :
    (IsSys W N T ↔ ((∀ s, (T s).IsHomogeneous N) ∧ Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T))) ∧ Commutes W T) ∧
    FixT T = {x | ∀ i, eval x (T i - X i) = 0} ∧
    (IsSys W N T → (IsRed T ↔ (Ideal.span (Set.range fun i => T i - X i)).IsRadical))
```

Differences and notes:

- Reader: `system_iff` SAME.
- The theorem holds for each degree `N ≥ 2`. "Homogeneous system of parameters" is: the polynomials are homogeneous of degree `N`, and the quotient by them has finite dimension.

## Section 3.3: the gradients of the basic invariants

Printed text:

> The gradients $\operatorname{grad} f_1, \ldots, \operatorname{grad} f_n$ for this form are equivariant fields, and they are a basis of the module of equivariant fields.
>
> [...]
>
> The coefficients of $\operatorname{grad} f_i$ have the degree $d_i - 1$, and this is a codegree plus $1$. So the codegrees are the numbers $d_i - 2$. In decreasing order this is $d^{*}_i = d_{n+1-i} - 2$, and (D) is the equation
>
> $$(d_i - 1) + (d_{n+1-i} - 1) = h \qquad (1 \le i \le n) .$$

Status: proved. Lean: `StrongParking.TextGradients.gradients_basis` (file `Remarks/TextGradients.lean`).

Formal text:

```lean
variable {n : ℕ}
theorem gradients_basis {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) :
    BasicFields (cx W) f (fun i s => pderiv s (f i)) (fun i => d i - 2) ∧ (∀ i, 2 ≤ d i) ∧
    (∀ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ s, ∑ i, aeval f (a i) * pderiv s (f i) = 0) → a = 0) ∧
    (∀ ds, IsCodegrees (cx W) ds → ∃ σ : Equiv.Perm (Fin n), ∀ i, ds i = d (σ i) - 2) ∧
    (Monotone d → ∀ i, (d i - 1) + (d (Fin.rev i) - 1) = orderOf c)
```

Differences and notes:

- Reader: `gradients_basis` SAME. The number h is the order of c here; clauses 1, 2 and 5 give h = d_n. Section 3.3 also says that W is irreducible over C and names the eigenvalues and a regular eigenvector of c; this theorem does not state these sentences; the next entry has them.
- The proof differs from the printed one: it compares degrees and does not use that the determinant is a product of the forms of the mirrors.
- The other sentences of the section are in the next entry.

## Section 3.3: irreducibility and the Coxeter elements

Printed text:

> An endomorphism of $V$ that commutes with $W$ has every normal vector of a mirror as an eigenvector. The simple roots of $W_0$ are such vectors and a basis, and two simple roots that are not orthogonal have the same eigenvalue. So the endomorphism is a scalar, and $W$ is irreducible on $V$.
>
> [...]
>
> This is the symmetry of the exponents: $h = d_n$ is the order of a Coxeter element of $W_0$, its eigenvalues are the numbers $e^{2\pi i(d_j-1)/h}$ with $1 \le d_j - 1 \le h-1$, and they are closed under complex conjugation [Humphreys 1990, Sections 3.16 to 3.19]. So the complexification of every finite irreducible real reflection group satisfies (D).
>
> If $n = 1$, then the Coxeter element is $c = -1$, $h = 2$, and every nonzero vector is a regular eigenvector.
>
> Let $n \ge 2$. Every Coxeter element $c$ acts as a rotation through $2\pi/h$ on a real plane that contains a vector on no mirror [Humphreys 1990, Sections 3.17 to 3.19]. The eigenvectors of $c$ for the eigenvalues $e^{\pm 2\pi i/h}$ in the complexification of this plane are vectors $x + iy$, where $x$ and $y$ are a basis of the real plane. A mirror that contains $x + iy$ contains $x$ and $y$, and so the plane, a contradiction. So these eigenvectors lie on no mirror. Therefore Theorem 3.1 applies to every Coxeter element $c$ and $\omega = e^{2\pi i/(kh)}$. With this $\omega$ as the generator of $C_{kh}$ it contains the Intermediate Conjecture for $W$.

Status: proved. Lean: `StrongParking.TextRealGroups.complex_irreducible`, `StrongParking.TextRealGroups.coxeter_spectrum`, `StrongParking.TextRealGroups.coxeter_plane`, `StrongParking.TextRealGroups.rank_one`, `StrongParking.TextApply.coxeter_applies` (files `Remarks/TextRealGroups.lean`, `Remarks/TextApply.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem complex_irreducible (hW : NCCount.IsFinIrrRefl W) (h1W : W ≠ ⊥) :
    (∀ U : Submodule ℂ (Fin n → ℂ), (∀ w : W, ∀ x ∈ U, cmat w.1 *ᵥ x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ w : W, A * cmat w.1 = cmat w.1 * A) → ∃ a : ℂ, A = a • 1) ∧
    IsCRG (cx W)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem coxeter_spectrum (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    (∀ i : Fin n, i.1 = n - 1 → d i = orderOf c) ∧
    (cmat c.1).charpoly = ∏ j, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c))) ∧
    (∀ j, 1 ≤ d j - 1 ∧ d j - 1 ≤ orderOf c - 1) ∧
    (∀ j, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c)) =
      Complex.exp (2 * Real.pi * Complex.I * ((d (Fin.rev j) : ℂ) - 1) / orderOf c)) ∧
    (∀ i, (d i - 1) + (d (Fin.rev i) - 1) = orderOf c) ∧
    IsDuality (cx W) (orderOf c)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem coxeter_plane (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ ‖x‖ = ‖y‖ ∧ ⟪x, y⟫ = 0 ∧
      c.1 x = Real.cos (2 * Real.pi / orderOf c) • x + Real.sin (2 * Real.pi / orderOf c) • y ∧
      c.1 y = -Real.sin (2 * Real.pi / orderOf c) • x + Real.cos (2 * Real.pi / orderOf c) • y ∧
      (∃ a b : ℝ, ∀ r ∈ W, NCCount.IsRefl r → r (a • x + b • y) ≠ a • x + b • y) ∧
      (∀ z : Fin n → ℂ, cmat c.1 *ᵥ z = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • z ↔ ∃ a : ℂ, z = a • (cr x.ofLp - Complex.I • cr y.ofLp)) ∧
      (∀ z : Fin n → ℂ, cmat c.1 *ᵥ z = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • z ↔ ∃ a : ℂ, z = a • (cr x.ofLp + Complex.I • cr y.ofLp)) ∧
      ∀ z : Fin n → ℂ, z ≠ 0 → (cmat c.1 *ᵥ z = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • z ∨ cmat c.1 *ᵥ z = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • z) →
        ∀ r ∈ W, NCCount.IsRefl r → cmat r *ᵥ z ≠ z
```

Formal text:

```lean
theorem rank_one {W : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) :
    (∀ x, c.1 x = -x) ∧ orderOf c = 2 ∧
    ∀ z : Fin 1 → ℂ, z ≠ 0 → cmat c.1 *ᵥ z = (-1 : ℂ) • z ∧ ∀ r ∈ W, NCCount.IsRefl r → cmat r *ᵥ z ≠ z
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem coxeter_applies (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (IsCRG (cx W) ∧ IsDuality (cx W) (orderOf c) ∧ IsPrimitiveRoot (PaperP.omR c m) ((m + 1) * orderOf c) ∧
      Printed.HasReg (cx W) (PaperP.omR c m ^ (m + 1))⁻¹ (e W c)) ∧
    (∀ T : Fin n → MvPolynomial (Fin n) ℂ,
      (Printed.IsSys (cx W) ((m + 1) * orderOf c + 1) T ↔ PaperP.IsSys W ((m + 1) * orderOf c + 1) T) ∧
      (Printed.IsRed T ↔ PaperP.Reduced T) ∧
      ((∃ Φ : (Fin n → ℂ) → Set (cx W) × (Fin (m + 2) → cx W), Set.BijOn Φ (Printed.FixT T) (LPark (e W c) (m + 1)) ∧
        (∀ w : cx W, ∀ x ∈ Printed.FixT T, mat w *ᵥ x ∈ Printed.FixT T ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        ∀ x ∈ Printed.FixT T, PaperP.omR c m • x ∈ Printed.FixT T ∧ Φ (PaperP.omR c m • x) = Printed.rotG (e W c) (Φ x)) ↔ PaperP.IsoR c m T)) ∧
    ∃ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T ∧ PaperP.Reduced T ∧ PaperP.IsoR c m T
```

Differences and notes:

- Reader: `complex_irreducible` SAME. `coxeter_spectrum` WEAKER than the whole paragraph on the degrees, because the basis of the gradients and the codegrees `d_i - 2` are not in it; `gradients_basis`, in the entry before this one, states both. `coxeter_plane` STRONGER: it gives all eigenvectors in `ℂ^n` for the two eigenvalues. `rank_one` SAME. `coxeter_applies` SAME. Theorem 3.1 has the sum n of the lengths, and the statement here has l(c); the two are equal, because l(c) = n (Theorem 3.1). This theorem does not state that equality.
- `complex_irreducible` has the hypothesis that `W` is not trivial. The step on the normal vectors of the mirrors is in the hand proof only.
- "Lies on no mirror" is: no reflection of `W` fixes the vector.
- `coxeter_applies` has the hypotheses of Theorem 3.1 for `W`, `c` and `ω`; the systems, the reduced systems and the bijections of Theorem 3.1 are those of the Intermediate Conjecture; and there is a reduced system with a bijection that commutes with both actions.

## Section 4.1: the discriminant and the covering

Printed text:

> Let $e_n = (0, \ldots, 0, 1) \in \mathbb C^n$, and let
>
> $$\mathcal D := \pi(\{x \in V : W_x \ne 1\}) .$$
>
> This is a closed algebraic subset of $\mathbb C^n$. The group $W$ acts freely on the set of regular vectors. So $\pi$ is an unramified Galois covering over $\mathbb C^n \setminus \mathcal D$ with the group $W$, and $\pi(x) \in \mathcal D$ if and only if $x$ is not regular.

Status: proved. Lean: `StrongParking.TextSection45.covering`, `StrongParking.TextPassages.disc_algebraic` (files `Remarks/TextSection45.lean`, `Remarks/TextPassages.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem covering (S : Setting W f d θ ds last h) :
    IsClosed (Disc W f) ∧ (∀ x, Pm f x ∈ Disc W f ↔ ¬ Regular W x) ∧ IsCoveringMapOn (Pm f) (Disc W f)ᶜ ∧
    (∀ x, Pm f x ∉ Disc W f → (∀ w : W, mat w *ᵥ x = x → w = 1) ∧ ∀ y, Pm f y = Pm f x ↔ ∃! w : W, mat w *ᵥ x = y)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem disc_algebraic (S : Setting W f d θ ds last h) :
    ∃ Δ : MvPolynomial (Fin n) ℂ, Δ ≠ 0 ∧ ∀ s : Fin n → ℂ, s ∈ Disc W f ↔ eval s Δ = 0
```

Differences and notes:

- Reader: `covering` WEAKER. Missing: D is an algebraic subset; only "closed" is stated. TextPassages.disc_algebraic states it. `disc_algebraic` STRONGER: D is the set of the zeros of one polynomial that is not 0.
- `covering` says "closed", and `disc_algebraic` says "algebraic": the set is the zero set of one polynomial.

## Section 4.3: roots and monodromy

Printed text:

> If $t_1, \ldots, t_n$ are the roots of $s$ with multiplicity, then $\lambda^ht_1, \ldots, \lambda^ht_n$ are the roots of $\lambda * s$ with multiplicity. This follows from (4.4) for $\lambda \ne 0$, and by continuity for $\lambda = 0$. In particular $0$ is the only root of the point $0 \in \mathbb C^n$, with multiplicity $n$. The roots of $s + t'e_n$ are the numbers $t_j - t'$.
>
> [...]
>
> If the loop $\gamma\gamma'$ first follows $\gamma$ and then $\gamma'$, then $w_{\gamma\gamma'} = w_\gamma w_{\gamma'}$, because $w_\gamma$ carries the lift of $\gamma'$ at $x$ to the lift of $\gamma'$ at $w_\gamma x$. The point $ux$ in place of $x$ gives $uw_\gamma u^{-1}$. A free homotopy of loops lifts, so freely homotopic loops have conjugate monodromies.

Status: proved. Lean: `StrongParking.TextSection45.roots_move`, `StrongParking.TextSection45.monodromy_rules`, `StrongParking.TextSection45.free_homotopy` (file `Remarks/TextSection45.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem roots_move (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) :
    (∀ s, (Rm last M0 M1 s).card = n) ∧ (∀ s t, t ∈ Rm last M0 M1 s ↔ IsRt W f last s t) ∧
    (∀ (l : ℂ) s, Rm last M0 M1 (wsc d l s) = (Rm last M0 M1 s).map fun t => l ^ h * t) ∧
    Rm last M0 M1 0 = Multiset.replicate n 0 ∧
    ∀ s (a : ℂ), Rm last M0 M1 (s + a • en last) = (Rm last M0 M1 s).map fun t => t - a
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem monodromy_rules (S : Setting W f d θ ds last h) {g g' : unitInterval → Fin n → ℂ} (hg : ∀ t, g t ∉ Disc W f) (hg' : ∀ t, g' t ∉ Disc W f)
    {x x' : unitInterval → Fin n → ℂ} (hx : Continuous x) (hx' : Continuous x') (h1 : ∀ t, Pm f (x t) = g t) (h2 : ∀ t, Pm f (x' t) = g' t)
    (h0 : x' 0 = x 0) {w w' : W} (hw : x 1 = mat w *ᵥ x 0) (hw' : x' 1 = mat w' *ᵥ x 0) :
    (∀ z : unitInterval → Fin n → ℂ, Continuous z → (∀ t, Pm f (z t) = g' t) → z 0 = x 1 → z 1 = mat (w * w') *ᵥ x 0) ∧
    ∀ (u : W) (z : unitInterval → Fin n → ℂ), Continuous z → (∀ t, Pm f (z t) = g t) → z 0 = mat u *ᵥ x 0 → z 1 = mat (u * w * u⁻¹) *ᵥ z 0
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem free_homotopy (S : Setting W f d θ ds last h) {H : unitInterval × unitInterval → Fin n → ℂ} (hH : Continuous H)
    (hD : ∀ u, H u ∉ Disc W f) (hloop : ∀ u, H (u, 0) = H (u, 1)) {x y : unitInterval → Fin n → ℂ} (hx : Continuous x) (hy : Continuous y)
    (hx' : ∀ t, Pm f (x t) = H (0, t)) (hy' : ∀ t, Pm f (y t) = H (1, t)) :
    (∃! w : W, x 1 = mat w *ᵥ x 0) ∧ (∃! w : W, y 1 = mat w *ᵥ y 0) ∧ ∀ w w' : W, x 1 = mat w *ᵥ x 0 → y 1 = mat w' *ᵥ y 0 → IsConj w w'
```

Differences and notes:

- Reader: `roots_move` SAME. `monodromy_rules` SAME. `free_homotopy` SAME. That the homotopy itself lifts is a step of the proof and not a clause.
- `Rm last M0 M1 s` is the list of the roots of `s` with multiplicity.
- For `λ = 0` the proof is direct and not by continuity.

## Text after Lemma 5.1

Printed text:

> For the groups that are generated by $n$ reflections Bessis proved that the restriction of $\Lambda$ to $\{\Lambda_1 = 0\}$ is finite [Bessis 2015, Theorem 5.3]. This is equivalent, because the roots of $s + t'e_n$ are the numbers $t_j - t'$.

Status: proved. Lean: `StrongParking.TextSection45.finite_restricted` (file `Remarks/TextSection45.lean`).

Formal text:

```lean
def IsFinRes (G : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ((Ideal.Quotient.mk (Ideal.span {p})).comp (aeval G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom).Finite
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem finite_restricted (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) :
    (∀ s (a : ℂ) i, eval (s + a • en last) (Λ i) = ((Rm last M0 M1 s).map fun t => t - a).esymm (i + 1)) ∧
    (∀ s, ∃! a : ℂ, eval (s + a • en last) (Λ ⟨0, last.pos⟩) = 0) ∧ IsFinMap Λ ∧
    IsFinRes Λ (Λ ⟨0, last.pos⟩) ∧ (IsFinMap Λ ↔ IsFinRes Λ (Λ ⟨0, last.pos⟩))
```

Differences and notes:

- Reader: `finite_restricted` SAME.
- Both maps are proved to be finite, so the equivalence itself is formal. The printed reason is the first two clauses. The theorem assumes (D) and not that `W` is generated by `n` reflections.

## Section 5.3: the fields L_r

Printed text:

> $$L_r(x) := E(x)\,r(-U(\pi(x)))\,e_n \qquad (x \in V) .$$
>
> This is a polynomial map $V \to V$. By (4.3) and (5.3),
>
> $$J(x)L_r(x) = U(\pi(x))\,r(-U(\pi(x)))\,e_n = A[tr](\pi(x)) .$$

Status: proved. Lean: `StrongParking.TextPassages.jac_field`, `StrongParking.TextSection45.field_L` (files `Remarks/TextPassages.lean`, `Remarks/TextSection45.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem jac_field (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1)
    (r : Polynomial ℂ) (x : Fin n → ℂ) :
    Jac f x *ᵥ ((Em f θ M1 x * Polynomial.aeval (-(Um last M0 M1 (Pm f x))) r) *ᵥ en last) =
      (Um last M0 M1 (Pm f x) * Polynomial.aeval (-(Um last M0 M1 (Pm f x))) r) *ᵥ en last ∧
    (Um last M0 M1 (Pm f x) * Polynomial.aeval (-(Um last M0 M1 (Pm f x))) r) *ᵥ en last = Apsi last M0 M1 (Polynomial.X * r) (Pm f x)
```

Formal text:

```lean
noncomputable def Lr (f : Fin n → MvPolynomial (Fin n) ℂ) (θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))
    (r : Polynomial ℂ) (x : Fin n → ℂ) : Fin n → ℂ := (Em f θ M1 x * Polynomial.aeval (-(Um last M0 M1 (Pm f x))) r) *ᵥ en last
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem field_L (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) :
    (∀ r : Polynomial ℂ, ∃ P : Fin n → MvPolynomial (Fin n) ℂ, ∀ x, (fun i => eval x (P i)) = Lr f θ last M0 M1 r x) ∧
    (∀ (r : Polynomial ℂ) {B : Fin n → MvPolynomial (Fin n) ℂ}, IsBf (Polynomial.X * r) B → ∀ x,
      dT (Ff f Λ) x *ᵥ Lr f θ last M0 M1 r x = fun i => eval (Pm (Ff f Λ) x) (B i)) ∧
    (∀ k x, Theta f θ last h M0 M1 k x = Lr f θ last M0 M1 (Polynomial.C (h : ℂ) * Polynomial.X ^ k) x) ∧
    (∀ x, x = Lr f θ last M0 M1 (Polynomial.C (h : ℂ)) x) ∧
    (∀ k x, Theta f θ last h M0 M1 k x - x = Lr f θ last M0 M1 (Polynomial.C (h : ℂ) * (Polynomial.X ^ k - 1)) x) ∧
    (∀ x, Jac f x *ᵥ x = (h : ℂ) • (Um last M0 M1 (Pm f x) *ᵥ en last)) ∧
    ∀ k : ℕ, 1 ≤ k → (Polynomial.derivative (Polynomial.C (h : ℂ) * (Polynomial.X ^ (k + 1) - Polynomial.X))).eval 0 = -(h : ℂ) ∧
      ∀ t : ℂ, t ^ k = 1 → (Polynomial.derivative (Polynomial.C (h : ℂ) * (Polynomial.X ^ (k + 1) - Polynomial.X))).eval t = (k : ℂ) * h
```

Differences and notes:

- Reader: `jac_field` SAME. `field_L` SAME. The display J(x) L_r(x) = A[tr](pi(x)) before (5.8) is not in it; it is TextPassages.jac_field.
- `field_L` also has the sentences after this display: `L_r` moves each root `t` with the speed `t r(t)`; `Θ` is `L_r` for `r = h t^k`; the identity is `L_r` for `r = h`; the derivatives of the speed `h(t^{k+1} - t)` are `-h` at 0 and `kh` at the `k`-th roots of unity.

## Section 5.3: the objects behind the construction

Printed text:

> The matrix $M$ of Section 4.2 is then, up to the order of its columns, the Gram matrix $G = ((\operatorname{grad} f_i, \operatorname{grad} f_j))$ as a function on the orbit space $\mathbb C^n$. The matrix $M_1$ becomes $\eta := \partial G/\partial s_n$.
>
> [...]
>
> The matrix $U = G\eta^{-1}$ is multiplication by the Euler field $h^{-1}\sum_i d_is_i\,\partial/\partial s_i$ in his Frobenius structure on the orbit space, and $\partial/\partial s_n$ is the unit field [Dubrovin 1998, Theorem 1 and Lemma 2.4]. Hence the system $\Theta$ is the lift to $V$ of $(-1)^kh$ times the power $k+1$ of the Euler field for the multiplication of the Frobenius structure. The criterion for a fixed point has a short form in these terms: $x$ is a fixed point of $\Theta$ if and only if the negative $\epsilon$ of the Euler field satisfies $\epsilon^{k+1} = \epsilon$ at $\pi(x)$.

Status: proved. Lean: `StrongParking.TextGradients.pencil_gram`, `StrongParking.TextSection45.euler_field`, `StrongParking.TextSection45.theta_lift`, `StrongParking.Frobenius.orbit_frobenius`, `StrongParking.Frobenius.theta_frobenius`, `StrongParking.Frobenius.real_frobenius` (files `Remarks/TextGradients.lean`, `Remarks/TextSection45.lean`, `Remarks/FrobeniusStructure.lean`). The definition of a Frobenius structure is in `Library/FlatStructure/FrobeniusStructure.lean`.

Formal text:

```lean
variable {n : ℕ}
theorem pencil_gram {f : Fin n → MvPolynomial (Fin n) ℂ} {last : Fin n} {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
    (hM : Printed.IsPencil f (fun j s => pderiv s (f (Fin.rev j))) last M0 M1) :
    (∀ x i j, (M0 i j + X last * M1 i j).eval (Printed.Pm f x) = (fun s => eval x (pderiv s (f i))) ⬝ᵥ fun s => eval x (pderiv s (f (Fin.rev j)))) ∧
    ∀ i j, pderiv last (M0 i j + X last * M1 i j) = M1 i j
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem euler_field (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) :
    Um last M0 M1 s *ᵥ en last = (h : ℂ)⁻¹ • fun i => (d i : ℂ) * s i
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem theta_lift (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (k : ℕ) (x : Fin n → ℂ)
    (star : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hunit : ∀ a, star a (en last) = a)
    (hU : ∀ a, star ((h : ℂ)⁻¹ • fun i => (d i : ℂ) * Pm f x i) a = Um last M0 M1 (Pm f x) *ᵥ a) :
    Jac f x *ᵥ Theta f θ last h M0 M1 k x =
      ((-1) ^ k * (h : ℂ)) • (star ((h : ℂ)⁻¹ • fun i => (d i : ℂ) * Pm f x i))^[k + 1] (en last)
```

Formal text:

```lean
structure IsFrobenius (last : Fin n) (d : Fin n → ℕ) (h : ℕ) (η : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ) : Prop where
  /-- the metric is symmetric and not degenerate -/
  symm : ηᵀ = η
  det : η.det ≠ 0
  /-- `c` is a symmetric tensor: the product is commutative and the metric is invariant, `⟨a · b, e⟩ = ⟨a, b · e⟩` -/
  comm : ∀ i j k, c i j k = c j i k
  invt : ∀ i j k, c i j k = c i k j
  /-- the product is associative -/
  assoc : ∀ i j k l, ∑ a, ∑ b, c i j a * C (η⁻¹ a b) * c b k l = ∑ a, ∑ b, c k j a * C (η⁻¹ a b) * c b i l
  /-- `∂_last` is the unit -/
  unit : ∀ i j, c last i j = C (η i j)
  /-- the derivative `∂_l c_ijk` is symmetric in the four indices (the condition of the potential) -/
  pot : ∀ i j k l, pderiv l (c i j k) = pderiv i (c l j k)
  /-- the metric and the product are homogeneous for the Euler field -/
  eulη : ∀ i j, ((d i : ℂ) + d j) * η i j = (h + 2) * η i j
  eulc : ∀ i j k, ∑ m, C (d m : ℂ) * X m * pderiv m (c i j k) = C (2 * h + 2 - d i - d j - d k : ℂ) * c i j k
```

Formal text:

```lean
def mul (η : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ) (t u v : Fin n → ℂ) : Fin n → ℂ :=
  fun m => ∑ i, ∑ j, ∑ k, u i * v j * eval t (c i j k) * η⁻¹ k m
```

Formal text:

```lean
def star (τ : Fin n → MvPolynomial (Fin n) ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ) (s u v : Fin n → ℂ) : Fin n → ℂ :=
  (Jac τ s)⁻¹ *ᵥ mul η c (Pm τ s) (Jac τ s *ᵥ u) (Jac τ s *ᵥ v)
```

Formal text:

```lean
def Eu (d : Fin n → ℕ) (h : ℕ) (s : Fin n → ℂ) : Fin n → ℂ := (h : ℂ)⁻¹ • fun i => (d i : ℂ) * s i
```

Formal text:

```lean
theorem orbit_frobenius {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d ds : Fin n → ℕ} {last : Fin n} {h : ℕ} {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
    (S : Setting (cx W) f d (fun j s => pderiv s (f (Fin.rev j))) ds last h) (hM : IsPencil f (fun j s => pderiv s (f (Fin.rev j))) last M0 M1) :
    ∃ (τ : Fin n → MvPolynomial (Fin n) ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ),
      IsFrobenius last d h η a ∧ (∃ Φ : MvPolynomial (Fin n) ℂ, ∀ i j k, pderiv i (pderiv j (pderiv k Φ)) = a i j k) ∧
      -- `τ` is a system of polynomial coordinates on the orbit space, `τ_i` has the weight `d_i`
      Function.Bijective (aeval τ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) ∧ (∀ s, (Jac τ s).det ≠ 0) ∧
      (∀ s, Jac τ s *ᵥ Eu d h s = Eu d h (Pm τ s)) ∧ (∀ s, Jac τ s *ᵥ en last = en last) ∧
      -- in the coordinates `τ` the contravariant metric `∂G/∂s_n` is the constant matrix `η⁻¹`
      (∀ s, Jac τ s * (evm M1 s).submatrix id Fin.rev * (Jac τ s)ᵀ = η⁻¹) ∧
      -- `U(s)` is the multiplication by the Euler field, and `e_n` is the unit
      (∀ s u, Um last M0 M1 s *ᵥ u = star τ η a s (Eu d h s) u) ∧ ∀ s u, star τ η a s (en last) u = u
```

Formal text:

```lean
theorem theta_frobenius {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d ds : Fin n → ℕ} {last : Fin n} {h : ℕ} {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
    (S : Setting (cx W) f d (fun j s => pderiv s (f (Fin.rev j))) ds last h) (hM : IsPencil f (fun j s => pderiv s (f (Fin.rev j))) last M0 M1) :
    ∃ (τ : Fin n → MvPolynomial (Fin n) ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ),
      IsFrobenius last d h η a ∧ (∃ Φ : MvPolynomial (Fin n) ℂ, ∀ i j k, pderiv i (pderiv j (pderiv k Φ)) = a i j k) ∧
      Function.Bijective (aeval τ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) ∧ (∀ s, (Jac τ s).det ≠ 0) ∧
      (∀ s, Jac τ s *ᵥ Eu d h s = Eu d h (Pm τ s)) ∧ (∀ s, Jac τ s *ᵥ en last = en last) ∧
      (∀ s, Jac τ s * (evm M1 s).submatrix id Fin.rev * (Jac τ s)ᵀ = η⁻¹) ∧
      (∀ s u, Um last M0 M1 s *ᵥ u = star τ η a s (Eu d h s) u) ∧ (∀ s u, star τ η a s (en last) u = u) ∧
      (∀ (k : ℕ) (x : Fin n → ℂ), Jac f x *ᵥ Theta f (fun j s => pderiv s (f (Fin.rev j))) last h M0 M1 k x =
        ((-1) ^ k * (h : ℂ)) • (star τ η a (Pm f x) (Eu d h (Pm f x)))^[k + 1] (en last)) ∧
      -- `x` is a fixed point of `Θ` if and only if `ε^(k+1) = ε` at `π(x)`, `ε` the negative of the Euler field
      ∀ (k : ℕ) (x : Fin n → ℂ), Theta f (fun j s => pderiv s (f (Fin.rev j))) last h M0 M1 k x = x ↔
        (star τ η a (Pm f x) (-Eu d h (Pm f x)))^[k + 1] (en last) = -Eu d h (Pm f x)
```

Formal text:

```lean
theorem real_frobenius {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    ∃ (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)), IsPencil f (fun j s => pderiv s (f (Fin.rev j))) last M0 M1 ∧
    ∃ (τ : Fin n → MvPolynomial (Fin n) ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ),
      IsFrobenius last d (orderOf c) η a ∧ (∀ s, (Jac τ s).det ≠ 0) ∧
      (∀ s, Jac τ s * (evm M1 s).submatrix id Fin.rev * (Jac τ s)ᵀ = η⁻¹) ∧
      (∀ s u, Um last M0 M1 s *ᵥ u = star τ η a s (Eu d (orderOf c) s) u) ∧ (∀ s u, star τ η a s (en last) u = u) ∧
      (∀ (k : ℕ) (x : Fin n → ℂ), Jac f x *ᵥ Theta f (fun j s => pderiv s (f (Fin.rev j))) last (orderOf c) M0 M1 k x =
        ((-1) ^ k * (orderOf c : ℂ)) • (star τ η a (Pm f x) (Eu d (orderOf c) (Pm f x)))^[k + 1] (en last)) ∧
      -- `x` is a fixed point of `Θ` if and only if `ε^(k+1) = ε` at `π(x)`, `ε` the negative of the Euler field
      ∀ (k : ℕ) (x : Fin n → ℂ), Theta f (fun j s => pderiv s (f (Fin.rev j))) last (orderOf c) M0 M1 k x = x ↔
        (star τ η a (Pm f x) (-Eu d (orderOf c) (Pm f x)))^[k + 1] (en last) = -Eu d (orderOf c) (Pm f x)
```

Differences and notes:

- Reader: `pencil_gram` SAME. `euler_field` WEAKER: it gives U(s) e_n = h^{-1}(d_1 s_1, .., d_n s_n) only. `theta_lift` WEAKER: it is about each multiplication with the two properties `hU` and `hunit` at one point. A separate reader compared the three theorems of `Remarks/FrobeniusStructure.lean` with the print, and the definition `IsFrobenius` with a description in words: MATCH ([`READERS.md`](READERS.md), Section 6).
- `real_frobenius` has no clause of its own for the potential, and none for the sentence that the flat coordinates carry the Euler field to the Euler field; `orbit_frobenius` and `theta_frobenius` have both.
- `orbit_frobenius` constructs the Frobenius structure for real `W`: polynomial coordinates `τ` on the orbit space, in which the metric is constant and the structure functions are polynomials with a polynomial potential. In it `U(s)` is the multiplication by the Euler field, `∂/∂s_n` is the unit field, and the contravariant metric is `∂G/∂s_n`. No published theorem is a hypothesis.
- `theta_frobenius` is the sentence that `Θ` is the lift of `(-1)^k h` times the power `k + 1` of the Euler field, and that `x` is a fixed point of `Θ` if and only if `ε^(k+1) = ε` at `π(x)`, `ε` the negative of the Euler field. `real_frobenius` has the same conclusions with only `W` and its basic invariants as data.
- That the structure is the one of Dubrovin is not stated as a uniqueness theorem. It has his unit field, his Euler field, his flat metric and his intersection form.
- `theta_lift` is kept: it holds for each group with (D) and each multiplication with the two properties.

## Section 6.2: the group Π_Z

Printed text:

> The group $\Pi_Z$ is free of rank $|Z|$.
>
> [...]
>
> The conjugates of the elements $\delta_z$, $z \in Z$, generate $\Pi_Z$.

Status: proved. Lean: `StrongParking.TextSection6.deck_free` (file `Remarks/TextSection6.lean`).

Formal text:

```lean
theorem deck_free {Z : Finset ℂ} (hZ : Z.Nonempty) {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} (H : IsUCov Z p) :
    Nonempty (FreeGroupBasis (Fin Z.card) (deck p)) ∧
    ∀ dz : ℂ → deck p, (∀ z ∈ Z, IsLoop p z (dz z)) → Subgroup.closure {δ | ∃ z ∈ Z, ∃ γ : deck p, δ = γ * dz z * γ⁻¹} = ⊤
```

Differences and notes:

- Reader: `deck_free` SAME.
- `IsUCov Z p` says that `p` is a universal covering of `ℂ - Z`, and `deck p` is its group.

## Section 6.2: Π_Z is the fundamental group

Printed text:

> Equivalently, a point of $\mathcal Y_Z$ is a point of $\mathbb C \setminus Z$ together with the homotopy class of a path to it from a fixed base point $R > R_Z$ on the positive real axis. Then $\delta_\infty$ is one full turn on the circle through the base point. The element $\delta_z$ is a loop that goes to $z$, turns once around $z$ and comes back.

Status: proved. Lean: `StrongParking.DeckGroup.deck_fundamental`, `StrongParking.DeckGroup.objects_exist` (file `Remarks/DeckGroup.lean`).

Differences and notes:

- `deck_fundamental` says that there is exactly one isomorphism from the group of the deck transformations to the fundamental group with a base point far out that maps `δ` to the class of the image of a path from `y` to `δ y`. It sends `δ_∞`, and no other element, to the class of the large circle, and the elements `δ` that belong to `z` are exactly those whose class is a loop that goes to `z`, turns once and comes back.
- `Pi1` has the product "first loop, then second loop". `objects_exist` says that the objects of the theorem exist.
- `reconstruction_fundamental` in the same file is Theorem 1.6 with this fundamental group.
- A separate reader compared `deck_fundamental` and `reconstruction_fundamental` with the print, and `objects_exist` with a description in words: MATCH ([`READERS.md`](READERS.md), Section 6). The first printed sentence, that a point of the covering is a point of $\mathbb C \setminus Z$ with a class of paths, has no clause of its own: the theorem is about each universal covering.

## Section 6.2: the elements δ of a point

Printed text:

> A lift of a small positive circle around $z$ that starts at $y$ ends at $\delta y$ for one $\delta \in \Pi_Z$. The elements $\delta$ for the different $y$ are a conjugacy class, and we choose one of them and call it $\delta_z$.

Status: proved. Lean: `StrongParking.TextDeckClass.turn_class`, `StrongParking.TextPassages.lifted_circle`, `StrongParking.TextSection6.loop_class` (files `Remarks/TextDeckClass.lean`, `Remarks/TextPassages.lean`, `Remarks/TextSection6.lean`).

Formal text:

```lean
def Near (Z : Finset ℂ) (z t : ℂ) : Prop := t ≠ z ∧ ∀ z' ∈ Z, z' ≠ z → ‖t - z‖ < ‖z' - z‖
```

Formal text:

```lean
def Turn (p : Y → Bs Z) (z : ℂ) (y : Y) (δ : deck p) : Prop :=
  ∃ l : ℝ → Y, Continuous l ∧ l 0 = y ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I)) ∧ l (2 * Real.pi) = δ • y
```

Formal text:

```lean
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z}
theorem turn_class (H : IsUCov Z p) (z : ℂ) :
    (∃ y, Near Z z (p y)) ∧
    (∀ y, Near Z z (p y) → ∃! δ : deck p, Turn p z y δ) ∧
    (∀ (y : Y) (δ : deck p), Near Z z (p y) → Turn p z y δ → ∀ t : Bs Z, Near Z z t → {δ' : deck p | ∃ y', p y' = t ∧ Turn p z y' δ'} = {δ' | IsConj δ δ'}) ∧
    (∃ C : ConjClasses (deck p), {δ : deck p | ∃ y, Near Z z (p y) ∧ Turn p z y δ} = C.carrier) ∧
    ∀ (y : Y) (δ : deck p), Near Z z (p y) → Turn p z y δ → ∀ δ' : deck p, IsLoop p z δ' ↔ IsConj δ δ'
```

Formal text:

```lean
theorem lifted_circle {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} (H : IsUCov Z p) (z : ℂ) (y : Y)
    (hr : ∀ z' ∈ Z, z' ≠ z → ‖(p y : ℂ) - z‖ < ‖z' - z‖) (hy : (p y : ℂ) ≠ z) :
    ∃ l : ℝ → Y, (Continuous l ∧ l 0 = y ∧ ∀ φ : ℝ, (p (l φ) : ℂ) = z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I)) ∧
      (∀ l' : ℝ → Y, (Continuous l' ∧ l' 0 = y ∧ ∀ φ : ℝ, (p (l' φ) : ℂ) = z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I)) → l' = l) ∧
      ∃! δ : deck p, l (2 * Real.pi) = δ • y
```

Formal text:

```lean
theorem loop_class {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} (H : IsUCov Z p) (z : ℂ) :
    ∃ δ : deck p, IsLoop p z δ ∧ ∀ δ' : deck p, IsLoop p z δ' ↔ IsConj δ δ'
```

Differences and notes:

- Reader: `turn_class` STRONGER: it gives both printed sentences; it adds the points `z` outside `Z` and the case that `Z` is empty, the points over one `t` already give the whole class, and the class is the set of the elements with `IsLoop`. `lifted_circle` WEAKER. Missing: the elements delta for the different y are one conjugacy class. `loop_class` WEAKER. Missing: for each starting point y the lifted circle ends at delta y for exactly one delta. TextPassages.lifted_circle states this.
- `lifted_circle`: the lift from `y` exists, and it ends at `δy` for exactly one `δ`. Missing in it: the elements `δ` for the different `y` are one conjugacy class.
- `loop_class`: the elements that belong to small positive circles around `z` (`IsLoop`) are exactly one conjugacy class. Missing in it: the sentence on each starting point `y`.
- In `turn_class`, "small" is `Near`: the circle through `p(y)` goes through no point of `Z` and encloses no point of `Z` other than `z`. The choice of `δ_z` is a definition. That the conjugates of the `δ_z` generate `Π_Z` is `deck_free`, in the entry before this one.

## Section 6.4: the label map is a bijection

Printed text:

> By Lemma 6.5 the map $\mathrm{lab}$ is a bijection from the set of these homomorphisms onto the set of tuples in $W$ with $v_0v_1 \cdots v_k = c$.

Status: proved. Lean: `StrongParking.TextSection6.label_bijection` (file `Remarks/TextSection6.lean`).

Formal text:

```lean
theorem label_bijection {n : ℕ} {W : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} (c : W) (m : ℕ) {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y}
    (H : IsUCov (Sig (m + 1)) p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i)) :
    Set.BijOn (labR c m ν) {ρ : deck p →* W | ρ δi = c⁻¹} {v | (List.ofFn v).prod = c} ∧
    ∀ ρ : deck p →* W, ρ δi = c⁻¹ →
      ρ ((List.ofFn fun i : Fin (m + 1) => ν (i + 1)).prod * δi) = (labR c m ν ρ 0)⁻¹ ∧ ∀ i : Fin (m + 1), ρ (ν (i + 1))⁻¹ = (labR c m ν ρ i.succ)⁻¹
```

Differences and notes:

- Reader: `label_bijection` SAME, for the elements delta_0 and delta_z of Lemma 6.5.
- The theorem also has (6.7), for the elements `δ_0` and `δ_z` that Lemma 6.5 gives.

## Text after Lemma 6.6: k divides l

Printed text:

> Let $k$ divide $l$, and let $\Theta_k$ and $\Theta_l$ be the two systems of Corollary 5.8(2). Then $V^{\Theta_k} \subseteq V^{\Theta_l}$. Let $x \in V^{\Theta_k}$ and $s = \pi(x)$. In the label of $s$ for the parameter $l$ the entries at the $l$-th roots of unity that are not $k$-th roots of unity are $1$, by part (1), because these numbers are not roots of $s$.

Status: proved. Lean: `StrongParking.GapLabels.identity_entries` (file `Remarks/LabelsForMultiples.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem identity_entries (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k m : ℕ} (hk : 1 ≤ k) (hkl : k ∣ m + 1) :
    {x | Theta f θ last h M0 M1 k x = x} ⊆ {x | Theta f θ last h M0 M1 (m + 1) x = x} ∧
    ∀ x, Theta f θ last h M0 M1 k x = x → RtsIn W f last (Sig (m + 1)) (Pm f x) ∧
      ∀ {c : W} {v : Fin n → ℂ}, mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v → Pm f v = en last →
      ∀ {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y}, IsUCov (Sig (m + 1)) p → IsEnd p j →
      ∀ {L : ℤ → ℂ → Y}, (∀ i, IsDel p j i (L i)) → ∀ {ν : ℤ → deck p}, (∀ i, IsNu p L i (ν i)) →
      ∀ {N : Set Y}, IsN0 p L N → ∀ {xs : Y → Fin n → ℂ}, IsXs f last h v p j (Pm f x) xs →
      ∀ {ρ : deck p →* W}, (∀ (δ : deck p) y, xs (δ • y) = mat (ρ δ) *ᵥ xs y) →
      ∀ i : Fin (m + 2), sgp m i ≠ 0 → sgp m i ^ k ≠ 1 → labR c m ν ρ i = 1
```

Differences and notes:

- Reader: SAME: the inclusion of the sets of fixed points, and the entry 1 at each `l`-th root of unity that is not a `k`-th root of unity.
- The number `l` is `m + 1`. The pencil and the covering data that define the label are hypotheses, as in the definition of the label. `deck` is the group of the deck transformations in Mathlib.

## Text before Lemma 7.2

Printed text:

> For real $W$ the next lemma needs no bundle. The eigenvalues of a real matrix of finite order are $1$, $-1$ and pairs $\{\lambda, \overline\lambda\}$. So $\alpha(w) = \frac12\operatorname{rk}(1-w)$ for such a matrix $w$, and both sides of the equation are $n/2$.

Status: proved. Lean: `StrongParking.TextClaims.alpha_real`, `StrongParking.TextClaims.angles_real` (file `Remarks/TextAngles.lean`).

Formal text:

```lean
variable {n : ℕ}
theorem alpha_real (A : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) (hA : A ^ N = 1) :
    alph (A.map Complex.ofReal) = (1 - A.map Complex.ofReal).rank / 2
```

Formal text:

```lean
variable {n : ℕ}
theorem angles_real {ι : Type*} (Z : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℝ) (Ai : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ z ∈ Z, ∃ N, 0 < N ∧ A z ^ N = 1) (hAi : ∃ N, 0 < N ∧ Ai ^ N = 1)
    (h1 : ∀ v : Fin n → ℂ, Ai.map Complex.ofReal *ᵥ v = v → v = 0) (hsum : ∑ z ∈ Z, (1 - (A z).map Complex.ofReal).rank = n) :
    ∑ z ∈ Z, alph ((A z).map Complex.ofReal) = n / 2 ∧ alph (Ai.map Complex.ofReal) = n / 2
```

Differences and notes:

- Reader: `alpha_real` SAME. `angles_real` STRONGER: no relation between the matrices is assumed.

## Section 7.2: the section for n = 1

Printed text:

> For $n = 1$ and $Z = \{z\}$ the section is $(t-z)^{1/h}v$.

Status: proved. Lean: `StrongParking.TextClaims.section_rank_one` (file `Remarks/TextSection.lean`).

Formal text:

```lean
variable {W : Subgroup (GL (Fin 1) ℂ)} {f : Fin 1 → MvPolynomial (Fin 1) ℂ} {d : Fin 1 → ℕ} {θ : Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℂ} {ds : Fin 1 → ℕ} {last : Fin 1} {h : ℕ}
variable {M0 M1 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℂ)}
variable {z : ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs {z}} {j : ℂ → Y}
theorem section_rank_one (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin 1 → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov {z} p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {δz : deck p} (hδz : IsLoop p z δz) {ρ : deck p →* W} (hρ : ρ δi = c⁻¹)
    (hlen : (1 - mat (ρ δz)).rank = 1) {Cc : Matrix (Fin 1) (Fin 1) ℂ} (hCc : IsUnit Cc.det) :
    ∃ a : Y → ℂ, Continuous a ∧ (∀ y, a y ^ h = p y - z) ∧ Tendsto (fun w => Complex.exp (-(w / h)) * a (j w)) (comap Complex.re atTop) (𝓝 1) ∧
      IsSec ρ j Cc (fun _ => 1 / h) Set.univ (fun y => a y • v) ∧
      ∀ g, IsSec ρ j Cc (fun _ => 1 / h) Set.univ g ↔ ∃ C : ℂ, ∀ y, g y = C • (a y • v)
```

Differences and notes:

- Reader: `section_rank_one` SAME.
- The function `a` is the branch of `(t - z)^{1/h}`. The theorem also says that the global sections are exactly the multiples of `a v`.

## Text after Corollary 8.9

Printed text:

> For $n = 1$ every system is reduced, because $T(x) = \alpha x^{kh+1}$ with $\alpha \ne 0$.

Status: proved. Lean: `StrongParking.TextClaims.rank_one_reduced` (file `Remarks/TextSystems.lean`).

Formal text:

```lean
theorem rank_one_reduced {W : Subgroup (GL (Fin 1) ℂ)} {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) {T : Fin 1 → MvPolynomial (Fin 1) ℂ} (hT : Printed.IsSys W (k * h + 1) T) :
    (∃ α : ℂ, α ≠ 0 ∧ T 0 = C α * X 0 ^ (k * h + 1)) ∧ IsRed T
```

Differences and notes:

- Reader: `rank_one_reduced` STRONGER: any subgroup of GL_1(C) and any h >= 1.
- `W` is any subgroup of `GL_1(ℂ)`.

## Text after Corollary 8.9: the group of all elements that fix the fixed space

Printed text:

> Indeed, for any other subgroup $H$ of $W_v$ we replace $H$ by the group of all elements of $W$ that fix $V^H$ pointwise. This is an isotropy group with the same fixed space, so it fixes the same elements of the fibre.

Status: proved. Lean: `StrongParking.GapIsotropy.isotropy_matrix`, `StrongParking.GapIsotropy.isotropy_group` (file `Remarks/IsotropyOfFixedSpaces.lean`), with `StrongParking.GapBurnside.same_fixed` (file `Remarks/FibresAsInducedSets.lean`).

Formal text (`Remarks/IsotropyOfFixedSpaces.lean`):

```lean
theorem isotropy_group {K E G : Type*} [Field K] [Infinite K] [AddCommGroup E] [Module K E] [Group G] [Finite G] (ρ : Representation K G E) (H : Subgroup G) :
    ∃ x : E, (∀ g, ρ g x = x ↔ ∀ y, (∀ u ∈ H, ρ u y = y) → ρ g y = y) ∧ (∀ u ∈ H, ρ u x = x) ∧
      ∀ y, (∀ u ∈ H, ρ u y = y) ↔ ∀ g, ρ g x = x → ρ g y = y
theorem isotropy_matrix {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} [Finite W] (H : Subgroup W) :
    ∃ x : Fin n → ℂ, (∀ w : W, mat w *ᵥ x = x ↔ ∀ y, (∀ u ∈ H, mat u *ᵥ y = y) → mat w *ᵥ y = y) ∧ (∀ u ∈ H, mat u *ᵥ x = x) ∧
      ∀ y, (∀ u ∈ H, mat u *ᵥ y = y) ↔ ∀ w : W, mat w *ᵥ x = x → mat w *ᵥ y = y
```

Formal text (`Remarks/FibresAsInducedSets.lean`):

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem same_fixed (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v)
    {T T' : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) (hT' : IsGoodMap W ((m + 1) * h + 1) T')
    {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ} (hΦ : IsDeformMap c m ω T T' Φ) {v : Fin n → ℂ} (hv : v ∈ VT T)
    {S S' : Set (W × ℕ)} (hS : ∀ g ∈ S, pmat ω g *ᵥ v = v) (hSS : S ⊆ S')
    (hfix : ∀ x : Fin n → ℂ, (∀ g ∈ S, pmat ω g *ᵥ x = x) → ∀ g ∈ S', pmat ω g *ᵥ x = x) :
    ∀ a ∈ LPark c (m + 1), Φ a = v → ((∀ g ∈ S, pact c m g a = a) ↔ ∀ g ∈ S', pact c m g a = a)
```

Differences and notes:

- Reader: each theorem alone WEAKER, all together STRONGER than the text. `isotropy_matrix` has the first half of the second sentence: the group of all elements that fix `V^H` pointwise is the stabilizer of a point `x`, it contains `H`, and it has the same fixed vectors as `H`. `isotropy_group` is this for every finite group and every representation over an infinite field.
- `same_fixed` has the last words: two sets `S ⊆ S'` of elements of `W × C_(kh)` with the same fixed vectors fix the same elements of the fibre over `v`. Here `S` is `H`, and `S'` is the larger group. The map `Φ` of Theorem 8.8 is a hypothesis of `same_fixed`.

## Text after Corollary 8.9: the class in the Burnside ring

Printed text:

> As $\Phi$ commutes with $G = W \times C_{kh}$, the class of $\mathrm{Park}_c(k)$ in the Burnside ring of $G$ is $\sum_v \operatorname{Ind}_{G_v}^{G}[\Phi^{-1}(v)]$, where $v$ runs through representatives of the $G$-orbits in $V^T$.

Status: proved. Lean: `StrongParking.GapBurnside.park_induced`, `StrongParking.GapBurnside.induced` (file `Remarks/FibresAsInducedSets.lean`).

Formal text:

```lean
variable {G A B : Type*} [Group G] [MulAction G A] [MulAction G B]
def indSetoid (H : Subgroup G) (X : Type*) [MulAction H X] : Setoid (G × X) where
  r p q := ∃ h : H, q.1 = p.1 * (h : G)⁻¹ ∧ q.2 = h • p.2
  iseqv := ⟨fun p => ⟨1, by simp, by simp⟩, fun {p q} ⟨h, h1, h2⟩ => ⟨h⁻¹, by simp [h1], by simp [h2]⟩,
    fun {p q r} ⟨h, h1, h2⟩ ⟨k, k1, k2⟩ => ⟨k * h, by simp [h1, k1, mul_assoc], by rw [k2, h2, mul_smul]⟩⟩
def Ind (H : Subgroup G) (X : Type*) [MulAction H X] : Type _ := Quotient (indSetoid H X)
def Ind.mk {H : Subgroup G} {X : Type*} [MulAction H X] (g : G) (x : X) : Ind H X := Quotient.mk (indSetoid H X) (g, x)
def Fib (Φ : A →[G] B) (v : B) : Type _ := {a : A // Φ a = v}
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem park_induced (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v)
    {T T' : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) (hT' : IsGoodMap W ((m + 1) * h + 1) T')
    {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ} (hΦ : IsDeformMap c m ω T T' Φ) :
    ∃ (_ : MulAction (W × Multiplicative (ZMod ((m + 1) * h))) (LPark c (m + 1))) (_ : MulAction (W × Multiplicative (ZMod ((m + 1) * h))) (VT T)),
      (∀ (w : W) (j : ℕ) (a : LPark c (m + 1)), ((w, Multiplicative.ofAdd (j : ZMod ((m + 1) * h))) • a).1 = Ract w ((Rgen c)^[j] a.1)) ∧
      (∀ (w : W) (j : ℕ) (x : VT T), ((w, Multiplicative.ofAdd (j : ZMod ((m + 1) * h))) • x).1 = ω ^ j • (mat w *ᵥ x.1)) ∧
      ∃ Ψ : LPark c (m + 1) →[W × Multiplicative (ZMod ((m + 1) * h))] VT T, (∀ a, (Ψ a).1 = Φ a.1) ∧
        ∀ R : Set (VT T), (∀ b : VT T, ∃! v, v ∈ R ∧ b ∈ MulAction.orbit (W × Multiplicative (ZMod ((m + 1) * h))) v) →
          ∃ F : (Σ v : R, Ind (MulAction.stabilizer (W × Multiplicative (ZMod ((m + 1) * h))) v.1) (Fib Ψ v.1)) ≃ LPark c (m + 1),
            (∀ (g : W × Multiplicative (ZMod ((m + 1) * h))) p, F (g • p) = g • F p) ∧
              ∀ (v : R) (g : W × Multiplicative (ZMod ((m + 1) * h))) (a : Fib Ψ v.1), F ⟨v, Ind.mk g a⟩ = g • a.1
theorem induced (Φ : A →[G] B) (R : Set B) (hR : ∀ b : B, ∃! v, v ∈ R ∧ b ∈ MulAction.orbit G v) :
    ∃ F : (Σ v : R, Ind (MulAction.stabilizer G v.1) (Fib Φ v.1)) ≃ A,
      (∀ (g : G) p, F (g • p) = g • F p) ∧ ∀ (v : R) (g : G) (a : Fib Φ v.1), F ⟨v, Ind.mk g a⟩ = g • a.1
```

Differences and notes:

- Reader: `park_induced` SAME. `induced` STRONGER: it holds for each map of sets with an action of a group.
- The Burnside ring is not defined in Lean. The theorem gives an isomorphism of sets with the action of `W × C_(kh)`, and the equality of the classes follows.
- `Ind H X` is the quotient of `G × X` by `(g, x) ~ (g h⁻¹, h x)`.

## Section 9.1: the display before Lemma 9.1

Printed text:

> $$T_X(x) := h\,E(x)X(\pi(x)), \qquad G_X(s) := U(s)X(s) - U(s)e_n .$$
>
> By (5.10), $U(s)e_n = h^{-1}(d_1s_1, \ldots, d_ns_n)$. This is the Euler field of $\mathbb C^n$ with the factor $h^{-1}$. By (4.3) and (4.5),
>
> $$d\pi_x(T_X(x) - x) = h\,G_X(\pi(x)) \qquad (x \in V) .$$

Status: proved. Lean: `StrongParking.TextClaims.dpi_TX` (file `Remarks/TextSystems.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem dpi_TX (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (X : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    Jac f x *ᵥ (TX f θ h M1 X x - x) = (h : ℂ) • GX last M0 M1 X (Pm f x)
```

Differences and notes:

- Reader: `dpi_TX` STRONGER: every polynomial map X, with no condition on the weights.
- The theorem has the last display. The formula for `U(s)e_n` is `StrongParking.TextSection45.euler_field`, in the entry on Section 5.3.

## Text after Corollary 9.7

Printed text:

> For example, let $W$ be the dihedral group of order $10$, so $h = 5$. Then the only $W$-equivariant map $V \to V$ with coordinates of degree $2$ is $0$.

Status: proved. Lean: `StrongParking.TextClaims.dihedral_ten` (file `Remarks/TextSystems.lean`).

Formal text:

```lean
theorem dihedral_ten (T : Fin 2 → MvPolynomial (Fin 2) ℂ) (hh : ∀ s, (T s).IsHomogeneous 2)
    (hT : ∀ (w : Dih 5) x, (fun s => eval (mat w *ᵥ x) (T s)) = mat w *ᵥ fun s => eval x (T s)) : ∀ s, T s = 0
```

Differences and notes:

- Reader: `dihedral_ten` SAME.

## Section 10: the order of a regular element

Printed text:

> If $w$ is $\theta$-regular, then $w$ and $\theta$ have the same order, because no element of $W$ except $1$ fixes a regular vector.

Status: proved. Lean: `StrongParking.TextOrders.regular_order` (file `Remarks/TextOrders.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem regular_order (hW : IsCRG W) :
    (∀ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) → ∀ w : W, mat w *ᵥ v = v → w = 1) ∧
    ∀ (w : W) (θ : ℂ), IsRegEl w θ → orderOf w = orderOf θ ∧ 0 < orderOf w
```

Differences and notes:

- Reader: `regular_order` STRONGER: both printed parts, without the condition (D).
- The first clause is the reason that the print gives, for each vector that no reflection of `W` fixes.

## Section 11: multichains

Printed text:

> For $k \ge 1$ this is the set of $W$-orbits in $\mathrm{Park}_c(k)$. Put $p_i := v_0v_1 \cdots v_{i-1}$. By the proof of Proposition A.3 in Appendix A the map $(v_0, \ldots, v_k) \mapsto (p_1, \ldots, p_k)$ is a bijection from $\mathrm{NC}^{(k)}$ onto the set of multichains $p_1 \le \cdots \le p_k$ in the poset $[1,c]$ of noncrossing partitions.

Status: proved. Lean: `StrongParking.TextClaims.multichains`, `StrongParking.TextClaims.orbit_map` (files `Remarks/TextRotations.lean`, `Remarks/TextOrbitMap.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}
theorem multichains (hW : IsCRG W) (hD : IsDuality W h) (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (k : ℕ) :
    Set.BijOn (fun (v : Fin (k + 1) → W) (i : Fin k) => pprod v ((i : ℕ) + 1)) (NC c k)
      {p | (∀ i, absLe (p i) c) ∧ ∀ i j, i ≤ j → absLe (p i) (p j)}
```

Differences and notes:

- Reader: `multichains` SAME. `orbit_map` STRONGER: a bijection of NC^(k) with the orbits, for all k >= 0, and no condition on W or c.
- `orbit_map` has its statement in the next entry. Its second clause sends a tuple to the set of the parking functions over it, and this set is one orbit.
- `absLe` is the absolute order.

## Section 11.1: the two rotations and their orders

Printed text:

> With $b := cv_kc^{-1}$ we define two maps from $\mathrm{NC}^{(k)}$ to itself,
>
> $$g(v_0, v_1, \ldots, v_k) := (bv_0b^{-1},\, b,\, v_1, \ldots, v_{k-1}) \qquad (k \ge 1),$$
>
> $$\hat g(v_0, v_1, \ldots, v_k) := (b,\, v_0,\, v_1, \ldots, v_{k-1}) \qquad (k \ge 0) .$$
>
> The first map is the action of (3.2) on the $W$-orbits. The products of the new tuples are $bv_0 \cdots v_{k-1} = c$, and the lengths do not change.
>
> An element of $\mathrm{NC}^{(k)}$ is determined by its last $k$ entries, so $g^k$ and $\hat g^{k+1}$ conjugate every entry by $c$. As $c^h$ fixes a regular vector, $c^h = 1$, and we get
>
> $$g^{kh} = 1, \qquad \hat g^{(k+1)h} = 1 .$$
>
> [...]
>
> For $k = 1$ and in terms of the entry $v_1$, $g$ is conjugation by $c$, and $\hat g$ is the map $v_1 \mapsto v_0 = cv_1^{-1}$, the inverse of a Kreweras complement.

Status: proved. Lean: `StrongParking.TextClaims.rotations_maps`, `StrongParking.TextClaims.rotations`, `StrongParking.TextClaims.orbit_map`, `StrongParking.TextClaims.kreweras` (files `Remarks/TextRotationMaps.lean`, `Remarks/TextRotations.lean`, `Remarks/TextOrbitMap.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem rotations_maps (c : W) :
    (∀ (m : ℕ) (v : Fin (m + 2) → W), rotG c v = Fin.cons (c * v (Fin.last _) * c⁻¹ * v 0 * (c * v (Fin.last _) * c⁻¹)⁻¹)
      (Fin.cons (c * v (Fin.last _) * c⁻¹) fun i : Fin m => v i.succ.castSucc)) ∧
    (∀ (k : ℕ) (v : Fin (k + 1) → W), rotH c v = Fin.cons (c * v (Fin.last _) * c⁻¹) fun i : Fin k => v i.castSucc) ∧
    (∀ m : ℕ, Set.BijOn (rotG c) (NC c (m + 1)) (NC c (m + 1))) ∧
    (∀ k : ℕ, Set.BijOn (rotH c) (NC c k) (NC c k)) ∧
    ∀ k : ℕ, Set.InjOn (fun (v : Fin (k + 1) → W) (i : Fin k) => v i.succ) (NC c k)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}
theorem rotations (hW : IsCRG W) (hD : IsDuality W h) (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) :
    (∀ (m : ℕ), ∀ v ∈ NC c (m + 1), (rotG c ^ (m + 1)) v = fun i => c * v i * c⁻¹) ∧ (∀ (k : ℕ), ∀ v ∈ NC c k, (rotH c ^ (k + 1)) v = fun i => c * v i * c⁻¹) ∧ c ^ h = 1 ∧
    (∀ (m : ℕ), ∀ v ∈ NC c (m + 1), (rotG c ^ ((m + 1) * h)) v = v) ∧ ∀ (k : ℕ), ∀ v ∈ NC c k, (rotH c ^ ((k + 1) * h)) v = v
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {c : W}
def Over (c : W) (k : ℕ) (v : Fin (k + 1) → W) : Set (Set W × (Fin (k + 1) → W)) := {a | a ∈ LPark c k ∧ a.2 = v}
def Orbit {k : ℕ} (a : Set W × (Fin k → W)) : Set (Set W × (Fin k → W)) := Set.range fun w : W => Ract w a
theorem orbit_map (c : W) :
    (∀ k : ℕ, ∀ a ∈ LPark c k, a.2 ∈ NC c k ∧ Over c k a.2 = Orbit a) ∧
    (∀ k : ℕ, Set.BijOn (Over c k) (NC c k) {O | ∃ a ∈ LPark c k, O = Orbit a}) ∧
    (∀ (m : ℕ), ∀ a ∈ LPark c (m + 1), Printed.rotG c a ∈ LPark c (m + 1) ∧ (Printed.rotG c a).2 = rotG c a.2 ∧ Printed.rotG c '' Orbit a = Orbit (Printed.rotG c a)) ∧
    ∀ (m : ℕ), ∀ v ∈ NC c (m + 1), Printed.rotG c '' Over c (m + 1) v = Over c (m + 1) (rotG c v)
theorem kreweras (hW : IsCRG W) (hD : IsDuality W h) (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) :
    (∀ v ∈ NC c 1, v 0 = c * (v 1)⁻¹ ∧ rotG c v 1 = c * v 1 * c⁻¹ ∧ rotH c v 1 = v 0) ∧
    Set.BijOn (fun v : Fin 2 → W => v 1) (NC c 1) {p | absLe p c} ∧
    Set.BijOn (fun p : W => p⁻¹ * c) {p | absLe p c} {p | absLe p c} ∧
    Set.InvOn (fun p : W => c * p⁻¹) (fun p : W => p⁻¹ * c) {p | absLe p c} {p | absLe p c} ∧
    ∀ p q : W, absLe p c → absLe q c → (absLe p q ↔ absLe (q⁻¹ * c) (p⁻¹ * c))
```

Differences and notes:

- Reader: `rotations_maps` WEAKER than the whole text before Theorem 11.1: the two maps, that they send `NC^(k)` to itself (here: bijectively, for any `W` and `c`) and the sentence on the last `k` entries are as printed; the other printed sentences of this entry are in `rotations`. `rotations` SAME for `g^k`, `ĝ^{k+1}`, `c^h = 1` and (11.4); that `g` and `ĝ` map `NC^(k)` to itself is not a clause of it. `orbit_map` STRONGER: a bijection of NC^(k) with the orbits, for all k >= 0, and no condition on W or c. `kreweras` SAME.
- That the products and the lengths of the new tuples are as printed is the clause that the maps send `NC^(k)` to itself.
- In `orbit_map`, `Printed.rotG` is the action of (3.2) on the parking functions, and `rotG` is the map `g`. In `kreweras`, the Kreweras complement is `p ↦ p⁻¹c` on `[1,c]`; it is a bijection that reverses the order.
- Not stated: the comparison with the maps of the literature.

## Text after Theorem 11.1: the actions need not be faithful

Printed text:

> The generator of the group of order $kh$ acts as $g$, for $k \ge 1$, and the generator of the group of order $(k+1)h$ acts as $\hat g$. These actions need not be faithful.

Status: proved. Lean: `StrongParking.TextNotFaithful.not_faithful` (file `Remarks/TextNotFaithful.lean`).

Formal text:

```lean
theorem not_faithful :
    IsCRG (Dih 4) ∧ IsDuality (Dih 4) 4 ∧ IsPrimitiveRoot (ze 4)⁻¹ 4 ∧ IsRegEl (cD 4) (ze 4)⁻¹ ∧
    (∀ m : ℕ, (0 < (m + 1) * 2 ∧ (m + 1) * 2 < (m + 1) * 4) ∧ (NC (cD 4) (m + 1)).Nonempty ∧ ∀ v ∈ NC (cD 4) (m + 1), (rotG (cD 4) ^ ((m + 1) * 2)) v = v) ∧
    ∀ k : ℕ, (0 < (k + 1) * 2 ∧ (k + 1) * 2 < (k + 1) * 4) ∧ (NC (cD 4) k).Nonempty ∧ ∀ v ∈ NC (cD 4) k, (rotH (cD 4) ^ ((k + 1) * 2)) v = v
```

Differences and notes:

- Reader: `not_faithful` STRONGER: an example, W = I_2(4), with all hypotheses of Section 11, for every k; the paper says only "need not be faithful".
- The example is the dihedral group of order 8 with `h = 4`: `g^{2k}` and `ĝ^{2(k+1)}` are the identity, and the groups have the orders `4k` and `4(k+1)`.

## Section 11.4, the first proof of Theorem 11.1 (3) and (4): the Hilbert series

Printed text:

> By the proof of (2) the sum $\sum_jq^{e_j}$ is the Hilbert series $\mathrm{Cat}^{(k)}(q)$.

Status: proved. Lean: `StrongParking.GapHilbert.hilbert` (file `Remarks/HilbertSeriesCounts.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
theorem hilbert (S : Setting W f d θ ds last h) {F : Fin n → MvPolynomial (Fin n) ℂ} {D : Fin n → ℕ} (hF : ∀ l, ∀ m ∈ (F l).support, wt d m = D l) (hD : ∀ l, 1 ≤ D l)
    (h0 : ∀ z : Fin n → ℂ, (∀ l, eval z (F l) = 0) → z = 0) {N : ℕ} (u : Fin N → Fin n →₀ ℕ)
    (hu : LinearIndependent ℂ (fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))))
    (hs : Submodule.span ℂ (Set.range fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))) = ⊤) :
    (∑ x, Polynomial.X ^ wt d (u x) : Polynomial ℕ).map (Nat.castRingHom ℤ) * ∏ i, (1 - Polynomial.X ^ d i) = ∏ i, (1 - Polynomial.X ^ D i)
```

Differences and notes:

- Reader: STRONGER. It holds for all weighted homogeneous `F_i` with the only common zero 0; the printed case is `D_i = kh + d_i`.
- The formula is written as a product: `(∑ q^(e_j)) ∏ (1 - q^(d_i)) = ∏ (1 - q^(D_i))`.

## Section 11.4, the first proof of Theorem 11.1 (3) and (4): the counts from Proposition 11.7

Printed text:

> (3) and (4). Take $\lambda = \omega^j$ in (3) and $\lambda = \eta^j$ in (4). It generates the same group as $\omega_0^j$ or $\eta_0^j$, respectively. So by Proposition 11.2 the tuples in question correspond to the zeros $s$ of $A[t^{k+1}-t]$ or of $A[t^{k+1}-1]$ with $\lambda * s = s$. We apply Proposition 11.7, which we prove below from Lemma 5.5 alone, with these fields as $(Q_1, \ldots, Q_n)$. They have the $N_k$ simple zeros of Section 11.2. The weights of the monomials of $Q_i$ are $kh+d_i$ and, respectively, $d_i$ or $d_i-h$, and $\lambda$ has the same power for both weights, because $\lambda^{kh} = 1$ or $\lambda^{(k+1)h} = 1$. So by that proposition the number of these zeros is $\sum_j\lambda^{e_j}$, where the exponents are the weights of certain monomials. By the proof of (2) the sum $\sum_jq^{e_j}$ is the Hilbert series $\mathrm{Cat}^{(k)}(q)$. In (3) the factors of (11.1) with $\lambda^{d_i} \ne 1$ have the value $1$ at $q = \lambda$, because $\lambda^{kh} = 1$, and the others have the value $(kh+d_i)/d_i$. This gives the product.

Status: proved. Lean: `StrongParking.GapSieve.counts_all` (file `Remarks/CountsForAllRoots.lean`), with the step `StrongParking.GapHilbert.counts_again` (file `Remarks/HilbertSeriesCounts.lean`).

Formal text (`Remarks/CountsForAllRoots.lean`):

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem counts_all (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (k : ℕ) {P : Polynomial ℕ} (hP : IsCat d h k P) :
    (∀ η : ℂ, IsPrimitiveRoot η ((k + 1) * h) → ∀ j : ℤ,
      ({t | t ∈ NC c k ∧ (rotH c ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (η ^ j)) ∧
    ∀ m : ℕ, k = m + 1 → ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ j : ℤ,
      ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j) ∧
      ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℚ) = ∏ i with (((m + 1) * h : ℕ) : ℤ) ∣ j * d i, ((((m + 1 : ℕ) : ℚ) * h + d i) / d i)
```

Formal text (`Remarks/HilbertSeriesCounts.lean`):

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem counts_again (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ}
    (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last) (k : ℕ)
    {F : Fin n → MvPolynomial (Fin n) ℂ} (hF : IsPoly F (Am last M0 M1 (k + 1))) :
    ∃ (N : ℕ) (u : Fin N → Fin n →₀ ℕ),
      LinearIndependent ℂ (fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))) ∧
      Submodule.span ℂ (Set.range fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))) = ⊤ ∧
      IsCat d h k (∑ x, Polynomial.X ^ wt d (u x)) ∧
      (∀ j : ℕ, ({t | t ∈ NC c k ∧ (rotH c ^ j) t = t}.ncard : ℂ) = ∑ x, (Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) * h)) ^ j) ^ wt d (u x)) ∧
      ∀ m : ℕ, k = m + 1 → ∀ j : ℕ, ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℂ) = ∑ x, (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h)) ^ j) ^ wt d (u x)
```

Differences and notes:

- Reader: `counts_all` SAME, for Theorem 11.1 (3) and (4): every primitive root of unity, every integer `j`, every `c` of the theorem, and the product formula. The polynomial `P` is `Cat^(k)`; that it exists is Theorem 11.1 (2).
- `counts_again` alone is WEAKER: it has both counts for one primitive root of unity and for the elements `c` with the eigenvalue `e^(-2πi/h)` that belong to it, from Proposition 11.7. `counts_all` takes its other cases from this one, with an automorphism of the complex numbers and Remark 8.5. It does not use `csp_three` and `csp_four`, the theorems for Theorem 11.1.
- The proof in Lean has the printed steps for one root of unity: the bijection of Proposition 11.2, Proposition 11.7 for the two fields, and the Hilbert series. For another root the print uses that `λ` generates the same group as the power of the first root; Lean uses an automorphism of the complex numbers there.
- That the sum is the Hilbert series is in the entry before this one.
- The proof with Bézout's theorem, which the paper prints after this one, is in the entry on Theorem 11.1.

## Section 11.6: the group of a flat

Printed text:

> The group $\Gamma_X := \{w \in W : wX = X\}/W_X$ acts faithfully on $X$.

Status: proved. Lean: `StrongParking.TextFlats.gamma_faithful` (file `Remarks/TextFlats.lean`).

Formal text:

```lean
variable {n : ℕ} (W : Subgroup (GL (Fin n) ℂ))
theorem gamma_faithful (X : Submodule ℂ (Fin n → ℂ)) :
    (∀ (w : setStab W X) (x : X), ((gamRep W X (QuotientGroup.mk w) x : X) : Fin n → ℂ) = mat w.1 *ᵥ x.1) ∧
    (∀ ν : Gam W X, (∀ x : X, gamRep W X ν x = x) → ν = 1) ∧ Function.Injective (gamRep W X)
```

Differences and notes:

- Reader: `gamma_faithful` STRONGER: every subgroup W and every subspace X, not only a flat.
- `Gam W X` is `Γ_X`, and `gamRep W X` is its action on `X`.

<a id="four-local"></a>
## Proof of Theorem 12.9, Steps 1 and 2. Invariant values and normal separation

Printed text (`strong:nr:pair` in `strong:nr:fourss`)

> Let $W$ satisfy (D), and call a degree $d$ \emph{unitary} if $d-1$ is prime to $h$.
>
> [...]
>
> Fix $i$ with $d_i = a$ and $j$ with $d_j = b$, and put $\tilde f \coloneqq \tilde f_i$ and $G \coloneqq F_j$. By Step 1, $\tilde f(v) \ne 0$ and $\kappa_j \ne 0$, and by Step 2, $L(G) \ne 0$.

Status: proved. Lean: `StrongParking.invariantValues`, `StrongParking.normalSeparation` in `Statements.lean`, from the theorems of the same names in `StrongParking.OpenCase` (`OpenCase.lean`).

| Proof in `OpenCase.lean` | Proposition in `StrongParking.Challenge` | Theorem in `StrongParking.Solution` |
|---|---|---|
| `StrongParking.OpenCase.invariantValues` | `Theorem_12_9_invariantValues` | `theorem_12_9_invariantValues` |
| `StrongParking.OpenCase.normalSeparation` | `Theorem_12_9_normalSeparation` | `theorem_12_9_normalSeparation` |

Formal text:

```lean
variable {n h : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ}
theorem invariantValues (hW : IsCRG W) (hh : 0 < h) (hd : IsDegrees W d)
    (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) :
    OpenCase.InvariantValues W d h
```

Formal text:

```lean
variable {n h : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ}
theorem normalSeparation (hW : IsCRG W) (hh : 0 < h) (hd : IsDegrees W d)
    (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) :
    OpenCase.NormalSeparation W d h
```

Differences and notes:

- The paper takes $v ≠ 0$ spanning the fixed space of its stabilizer. `Vertex` uses the common fixed space of the reflections fixing $v$. These spaces agree for a reflection group by Steinberg's theorem on point stabilizers. The Lean construction chooses a vertex by maximizing the number of such reflections.
- For every unitary degree $k<h$, Step 1 supplies a homogeneous invariant of degree $k$ nonzero at $v$. Steps 1 and 2 supply a homogeneous equivariant field $B$ of degree $h+1-k$ with $L(B) ≠ 0$. Lean asks for existence. The invariant and field may be different from the specific normalized ones in the print.
- The second fact applies to **every** reflection $r$ fixing $v$ and every $x$ with $rx ≠ x$. With $u=x-rx$, the two scalars in `Column` satisfy $B(v)=sv$ and $dB(v)u=tu$. Thus $L(B)=t-s$. The two facts allow any degree and codegree lists paired by a permutation and require no decomposition of $h$.
- The algebraic proof uses a differential equation for polynomials on the quotient line and the normal derivative of the parking map. The proof of [Theorem 12.9](#unitary-pair) also treats factors of degrees that need not be unitary. Its use of Step 3 is confined to weights that cannot be split further. Neither local statement asserts the printed normal form or Step 3.

## Section 13.1: the mirrors and the reduced factorizations

Printed text:

> Let $W = I_2(m)$, $m \ge 3$. Then $h = m$ and $\zeta = \omega_0^k$. We use coordinates $(z,w)$ of $V = \mathbb C^2$ for which the real form is $w = \overline z$. The group $W$ consists of the rotations $(z,w) \mapsto (\zeta^j z, \zeta^{-j}w)$ and of the $m$ reflections
>
> $$s_l(z,w) = (\zeta^{-l}w,\ \zeta^{l}z), \qquad l \in \mathbb Z/m .$$
>
> The mirror of $s_l$ is the line $w = \zeta^l z$. We take the Coxeter element $c(z,w) = (\zeta^{-1}z, \zeta w)$.
>
> Then $s_l\,s_{l-1} = c$ for every $l$, so the reduced factorizations of $c$ are the $m$ pairs $(s_l, s_{l-1})$.
>
> The vector $(1,0)$ lies on no mirror and has the eigenvalue $\zeta^{-1} = \omega_0^{-k}$ for $c$.

Status: proved. Lean: `StrongParking.TextClaims.factorizations`, `StrongParking.TextClaims.vector_regular`, `StrongParking.TextClaims.case_C_two`, `StrongParking.TextClaims.table_C`, `StrongParking.TextDihedralCoxeter.dihedral_coxeter` (files `Remarks/TextDihedral.lean`, `Remarks/TextRotationMaps.lean`, `Remarks/TextDegrees.lean`, `Remarks/TextDihedralCoxeter.lean`).

Formal text:

```lean
variable {m : ℕ}
theorem factorizations (hm : 3 ≤ m) :
    (∀ l : ℤ, sD m l * sD m (l - 1) = cD m) ∧ rlen (cD m) = 2 ∧
    {L : List (Dih m) | (∀ r ∈ L, IsRefl r) ∧ L.prod = cD m ∧ (L.length : ℕ∞) = rlen (cD m)} = Set.range (fun l : ZMod m => [sD m (l.val : ℤ), sD m ((l.val : ℤ) - 1)]) ∧
    (∀ l l' : ℤ, sD m l = sD m l' ↔ (l : ZMod m) = l') ∧
    {L : List (Dih m) | (∀ r ∈ L, IsRefl r) ∧ L.prod = cD m ∧ (L.length : ℕ∞) = rlen (cD m)}.ncard = m
```

Formal text:

```lean
variable {m : ℕ}
theorem vector_regular (hm : 3 ≤ m) :
    (∀ (l : ℤ) (z w : ℂ), mat (sD m l) *ᵥ ![z, w] = ![z, w] ↔ w = ze m ^ l * z) ∧
    (∀ r : Dih m, IsRefl r ↔ ∃ l : ℤ, r = sD m l) ∧
    Regular (Dih m) ![1, 0] ∧ mat (cD m) *ᵥ ![1, 0] = (ze m)⁻¹ • ![1, 0] ∧
    ∀ k : ℕ, 1 ≤ k → (ze m)⁻¹ = (Complex.exp (2 * Real.pi * Complex.I / ((k : ℂ) * m)))⁻¹ ^ k
```

Formal text:

```lean
noncomputable def J (x : E2) : Fin 2 → ℂ := ![(x 0 : ℂ) + Complex.I * x 1, (x 0 : ℂ) - Complex.I * x 1]
variable {m : ℕ}
theorem dihedral_coxeter (hm : 3 ≤ m) :
    (∀ y : Fin 2 → ℂ, y 1 = (starRingEnd ℂ) (y 0) ↔ ∃ x : E2, J x = y) ∧
    (∃ (W : Subgroup (E2 ≃ₗᵢ[ℝ] E2)) (φ : W ≃* Dih m) (c : W), NCCount.IsFinIrrRefl W ∧ (∀ (w : W) (x : E2), J (w.1 x) = mat (φ w) *ᵥ J x) ∧
      NCCount.IsCoxeterElt W c ∧ φ c = cD m ∧ orderOf c = m) ∧
    (∀ z w : ℂ, mat (cD m) *ᵥ ![z, w] = ![(ze m)⁻¹ * z, ze m * w]) ∧ orderOf (cD m) = m ∧
    IsDuality (Dih m) m ∧ (∀ h, IsDuality (Dih m) h → h = m) ∧
    (∀ (l : ℤ) (z w : ℂ), mat (sD m l) *ᵥ ![z, w] = ![(ze m ^ l)⁻¹ * w, ze m ^ l * z]) ∧
    {r : Dih m | IsRefl r} = Set.range (fun l : ZMod m => sD m (l.val : ℤ)) ∧ {r : Dih m | IsRefl r}.ncard = m
```

Differences and notes:

- Reader: `factorizations` SAME; the sentence that `(1,0)` lies on no mirror is not in it. `vector_regular` WEAKER than the whole paragraph: the mirror of `s_l`, the list of the reflections and the two sentences on `(1,0)` are as printed; `s_l s_{l-1} = c` and the factorizations are in `factorizations`. `dihedral_coxeter` SAME, for the sentences that c is a Coxeter element, that h = m, and that the reflections are the m maps s_l. Not in it: the mirror of s_l and the two sentences on (1,0), which TextClaims.vector_regular has, and s_l s_(l-1) = c with the m reduced factorizations, which TextClaims.factorizations has.
- `Dih m` is the group of the printed maps. `dihedral_coxeter` gives a finite irreducible real reflection group `W`, an isomorphism of `W` onto `Dih m` that the coordinates `J` carry into the printed action, and a Coxeter element of `W` that goes to `c`. `J` is the map from `ℝ²` onto the real form `w = z̄`.
- `case_C_two` says that `I_2(m)` is the group `G(m,m,2)`, and `table_C` gives its degrees and the condition (D) with the number `m`; their statements are in the entries on Section 13.3.
- The equation `ζ = ω_0^k` is the last clause of `vector_regular`.

## Text after Proposition 13.1

Printed text:

> For $k = 1$ and $k = 2$ the first components are
>
> $$z^{m+1} + 3zw^m \qquad\text{and}\qquad z^{2m+1} + 10z^{m+1}w^m + 5zw^{2m} .$$
>
> The sign of the invariant $-(z^m+w^m)$ is a choice. With the invariant $z^m+w^m$ the map $\Theta$ is multiplied by $(-1)^k$.

Status: proved. Lean: `StrongParking.TextClaims.first_components`, `StrongParking.TextClaims.sign_rule`, `StrongParking.TextClaims.sign_rule_data` (file `Remarks/TextDihedral.lean`).

Formal text:

```lean
variable {m : ℕ}
theorem first_components (hm : 3 ≤ m) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1) (z w : ℂ) :
    Theta (fD m) (θD m) 1 m M0 M1 1 ![z, w] 0 = z ^ (m + 1) + 3 * z * w ^ m ∧
    Theta (fD m) (θD m) 1 m M0 M1 2 ![z, w] 0 = z ^ (2 * m + 1) + 10 * z ^ (m + 1) * w ^ m + 5 * z * w ^ (2 * m)
```

Formal text:

```lean
variable {m : ℕ}
theorem sign_rule (hm : 3 ≤ m) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1)
    {d' : Fin 2 → ℕ} {θ' : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ} {ds' : Fin 2 → ℕ} {h' : ℕ} {M0' M1' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)}
    (S' : Setting (Dih m) ![X 0 * X 1, X 0 ^ m + X 1 ^ m] d' θ' ds' 1 h') (hM' : IsPencil ![X 0 * X 1, X 0 ^ m + X 1 ^ m] θ' 1 M0' M1') (k : ℕ) (x : Fin 2 → ℂ) :
    h' = m ∧ Theta ![X 0 * X 1, X 0 ^ m + X 1 ^ m] θ' 1 h' M0' M1' k x = (-1 : ℂ) ^ k • Theta (fD m) (θD m) 1 m M0 M1 k x
```

Formal text:

```lean
variable {m : ℕ}
theorem sign_rule_data (hm : 3 ≤ m) : ∃ d' θ' ds' M0' M1', Setting (Dih m) ![X 0 * X 1, X 0 ^ m + X 1 ^ m] d' θ' ds' 1 m ∧ IsPencil ![X 0 * X 1, X 0 ^ m + X 1 ^ m] θ' 1 M0' M1'
```

Differences and notes:

- Reader: `first_components` SAME. `sign_rule` SAME. `sign_rule_data` SAME; an auxiliary statement: it says that sign_rule is not empty.
- `sign_rule_data` says that basic data with the invariant `z^m + w^m` exist, so `sign_rule` is not empty.

## Text after Proposition 13.2

Printed text:

> For $m = 3$ and $k = 1$ this bijection is the map $\Psi$ of Proposition 8.1, by Example 6.7.

Status: proved. Lean: `StrongParking.TextClaims.points_eq_Psi` (file `Remarks/TextPsi.lean`).

Formal text:

```lean
theorem points_eq_Psi {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    -- the two maps exist
    (∃ Ψ : Set (Dih 3) × (Fin 2 → Dih 3) → (Fin 2 → ℂ), (∀ s P L, LabAt (fD 3) 1 3 (cD 3) vv 0 s L P → ∀ u : Dih 3, Ψ (cosetFix u (L 0), L) = mat u *ᵥ P) ∧
      Set.BijOn Ψ (LPark (cD 3) 1) {x | Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x}) ∧
    (∃ Φ : Set (Dih 3) × (Fin 2 → Dih 3) → (Fin 2 → ℂ), (∀ u v p, Row 3 1 v p → Φ (cosetFix u (v 0), v) = mat u *ᵥ p) ∧
      Set.BijOn Φ (LPark (cD 3) 1) {x | Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x}) ∧
    -- they are equal
    ∀ Ψ Φ : Set (Dih 3) × (Fin 2 → Dih 3) → (Fin 2 → ℂ),
      (∀ s P L, LabAt (fD 3) 1 3 (cD 3) vv 0 s L P → ∀ u : Dih 3, Ψ (cosetFix u (L 0), L) = mat u *ᵥ P) →
      (∀ u v p, Row 3 1 v p → Φ (cosetFix u (v 0), v) = mat u *ᵥ p) → ∀ a ∈ LPark (cD 3) 1, Φ a = Ψ a
```

Differences and notes:

- Reader: `points_eq_Psi` SAME.

## Section 13.2: the group A_2

Printed text:

> Let $W = S_3$ act on $V = \{x \in \mathbb C^3 : x_1+x_2+x_3 = 0\}$, where $\sigma \in W$ maps the basis vector $e_i$ of $\mathbb C^3$ to $e_{\sigma(i)}$. Here $h = 3$ and $\zeta = e^{2\pi i/3}$. Let $z = x_1+\zeta x_2+\zeta^2x_3$ and $w = x_1+\zeta^2x_2+\zeta x_3$. This is the case $m = 3$. Let $k = 1$, so $\omega_0 = \zeta$. With $p_2 = x_1^2+x_2^2+x_3^2$ and $p_3 = x_1x_2x_3$ we have $zw = \frac32p_2$ and $z^3+w^3 = 27p_3$ on $V$, and the map $(z^4+3zw^3,\ w^4+3wz^3)$ is
>
> $$\Theta(x)_i = 27p_3\,x_i + 9p_2\,x_i^2 - 3p_2^2 \qquad (i = 1,2,3) .$$
>
> Here $s_0 = (2\,3)$, $s_1 = (1\,3)$, $s_2 = (1\,2)$ and $c = s_ls_{l-1} = (1\,3\,2)$. The five orbits of fixed points and their labels $(v_0;v_1)$ of Example 6.7 are as follows, with $\lambda = 4^{-1/3}/3$.
>
> | $(v_0;v_1)$ | $p$ | size of the orbit |
> |---|---|---|
> | $(c;1)$ | $(0,0,0)$ | $1$ |
> | $(1;c)$ | $\frac13(1,\zeta^2,\zeta)$ | $6$ |
> | $((2\,3);(1\,2))$ | $\lambda\,(2,-1,-1)$ | $3$ |
> | $((1\,3);(2\,3))$ | $\zeta^2\lambda\,(-1,2,-1)$ | $3$ |
> | $((1\,2);(1\,3))$ | $\zeta\lambda\,(-1,-1,2)$ | $3$ |
>
> These are $16 = (3+1)^2$ points. The last three orbits together are the $9$ points $\zeta^j\lambda\,y$, where $y$ is a permutation of $(2,-1,-1)$. Multiplication by $\zeta$ permutes these three orbits cyclically.

Status: proved. Lean: `StrongParking.TextClaims.A2_formulas`, `StrongParking.TextClaims.A2_table` (file `Remarks/TextA2.lean`).

Formal text:

```lean
noncomputable def zw (x : Fin 3 → ℂ) : Fin 2 → ℂ := ![x 0 + ze 3 * x 1 + ze 3 ^ 2 * x 2, x 0 + ze 3 ^ 2 * x 1 + ze 3 * x 2]
```

Formal text:

```lean
def TA (x : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => 27 * (x 0 * x 1 * x 2) * x i + 9 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * x i ^ 2 - 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2
```

Formal text:

```lean
def V3 : Set (Fin 3 → ℂ) := {x | x 0 + x 1 + x 2 = 0}
```

Formal text:

```lean
def pact (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => x (σ⁻¹ i)
```

Formal text:

```lean
def orb (p : Fin 3 → ℂ) : Set (Fin 3 → ℂ) := Set.range fun σ : Equiv.Perm (Fin 3) => pact σ p
```

Formal text:

```lean
noncomputable def lam : ℂ := (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) / 3
```

Formal text:

```lean
noncomputable def P1 : Fin 3 → ℂ := (1 / 3 : ℂ) • ![1, ze 3 ^ 2, ze 3]
```

Formal text:

```lean
noncomputable def Q0 : Fin 3 → ℂ := lam • ![2, -1, -1]
```

Formal text:

```lean
noncomputable def Q1 : Fin 3 → ℂ := (ze 3 ^ 2 * lam) • ![-1, 2, -1]
```

Formal text:

```lean
noncomputable def Q2 : Fin 3 → ℂ := (ze 3 * lam) • ![-1, -1, 2]
```

Formal text:

```lean
theorem A2_formulas {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    (∀ v, ∃! x, x ∈ V3 ∧ zw x = v) ∧
    (∀ x ∈ V3, zw x 0 * zw x 1 = 3 / 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧ zw x 0 ^ 3 + zw x 1 ^ 3 = 27 * (x 0 * x 1 * x 2) ∧ TA x ∈ V3 ∧
      zw (TA x) = ![zw x 0 ^ 4 + 3 * zw x 0 * zw x 1 ^ 3, zw x 1 ^ 4 + 3 * zw x 1 * zw x 0 ^ 3] ∧ zw (TA x) = Theta (fD 3) (θD 3) 1 3 M0 M1 1 (zw x)) ∧
    -- the reflections and the Coxeter element as permutations of the coordinates
    (∀ x, zw (pact (Equiv.swap 1 2) x) = mat (sD 3 0) *ᵥ zw x ∧ zw (pact (Equiv.swap 0 2) x) = mat (sD 3 1) *ᵥ zw x ∧ zw (pact (Equiv.swap 0 1) x) = mat (sD 3 2) *ᵥ zw x) ∧
    (∃ c : Equiv.Perm (Fin 3), c 0 = 2 ∧ c 2 = 1 ∧ c 1 = 0 ∧ ∀ x, zw (pact c x) = mat (cD 3) *ᵥ zw x) ∧
    (∀ σ : Equiv.Perm (Fin 3), ∃ g : Dih 3, ∀ x, zw (pact σ x) = mat g *ᵥ zw x) ∧ ∀ g : Dih 3, ∃ σ : Equiv.Perm (Fin 3), ∀ x, zw (pact σ x) = mat g *ᵥ zw x
```

Formal text:

```lean
theorem A2_table {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    {x | x ∈ V3 ∧ TA x = x} = orb 0 ∪ orb P1 ∪ (orb Q0 ∪ orb Q1 ∪ orb Q2) ∧ {x | x ∈ V3 ∧ TA x = x}.ncard = 16 ∧ (16 : ℕ) = (3 + 1) ^ 2 ∧
    (orb 0).ncard = 1 ∧ (orb P1).ncard = 6 ∧ (orb Q0).ncard = 3 ∧ (orb Q1).ncard = 3 ∧ (orb Q2).ncard = 3 ∧
    -- the labels of Example 6.7 at the points
    LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw 0)) ![cD 3, 1] (zw 0) ∧ LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw P1)) ![1, cD 3] (zw P1) ∧
    LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw Q0)) ![sD 3 0, sD 3 2] (zw Q0) ∧ LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw Q1)) ![sD 3 1, sD 3 0] (zw Q1) ∧
    LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw Q2)) ![sD 3 2, sD 3 1] (zw Q2) ∧
    -- the last three orbits
    orb Q0 ∪ orb Q1 ∪ orb Q2 = {x | ∃ (j : Fin 3) (σ : Equiv.Perm (Fin 3)), x = (ze 3 ^ (j : ℕ) * lam) • pact σ ![2, -1, -1]} ∧ (orb Q0 ∪ orb Q1 ∪ orb Q2).ncard = 9 ∧
    (fun x => ze 3 • x) '' orb Q0 = orb Q2 ∧ (fun x => ze 3 • x) '' orb Q2 = orb Q1 ∧ (fun x => ze 3 • x) '' orb Q1 = orb Q0
```

Differences and notes:

- Reader: `A2_formulas` SAME. `A2_table` SAME.
- The coordinates `x_1, x_2, x_3` have the numbers 0, 1, 2 in Lean.
- `A2_formulas` has the formulas, and `A2_table` has the table and the sentences after it.

## Section 13.3: the table of the degrees

Printed text:

> The next table contains the degrees $d_i$ and the codegrees $d^{*}_i$ of these groups; [Orlik and Solomon 1980, Table 2] lists the numbers $d_i - 1$ and $d^{*}_i + 1$.
>
> | $W$ | degrees | codegrees |
> |---|---|---|
> | $S_h$ | $2, 3, \ldots, h$ | $h-2, \ldots, 1, 0$ |
> | $G(d,1,n)$ | $d, 2d, \ldots, nd$ | $(n-1)d, \ldots, d, 0$ |
> | $G(d,d,n)$ | $d, 2d, \ldots, (n-1)d,\ n$ | $(n-2)d, \ldots, d, 0,\ (n-1)d-n$ |
>
> In each row the entries in the same place add up to $h$. So this holds also when the degrees are put in increasing order, and these groups satisfy (D).

Status: proved. Lean: `StrongParking.TextClaims.table_A`, `StrongParking.TextClaims.table_B`, `StrongParking.TextClaims.table_C` (file `Remarks/TextDegrees.lean`).

Formal text:

```lean
variable {n : ℕ}
theorem table_A (hn : 0 < n) {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0) :
    (∀ d, IsDegrees (Wg φ 1 False) d → ∃ ρ : Equiv.Perm (Fin n), ∀ i, d (ρ i) = i + 2) ∧
    (∀ ds, IsCodegrees (Wg φ 1 False) ds → ∃ ρ : Equiv.Perm (Fin n), ∀ i, ds (ρ i) = (n + 1) - 2 - i) ∧
    (∀ i : Fin n, ((i : ℕ) + 2) + ((n + 1) - 2 - i) = n + 1) ∧ IsDuality (Wg φ 1 False) (n + 1)
```

Formal text:

```lean
variable {n : ℕ}
theorem table_B {e m : ℕ} (he : 2 ≤ e) :
    (∀ d, IsDegrees (Wg (n := m + 1) LinearMap.id e False) d → ∃ ρ : Equiv.Perm (Fin (m + 1)), ∀ i, d (ρ i) = (i + 1) * e) ∧
    (∀ ds, IsCodegrees (Wg (n := m + 1) LinearMap.id e False) ds → ∃ ρ : Equiv.Perm (Fin (m + 1)), ∀ i, ds (ρ i) = (m - i) * e) ∧
    (∀ i : Fin (m + 1), ((i : ℕ) + 1) * e + (m - i) * e = (m + 1) * e) ∧ IsDuality (Wg (n := m + 1) LinearMap.id e False) ((m + 1) * e)
```

Formal text:

```lean
variable {n : ℕ}
theorem table_C {e m : ℕ} (he : 2 ≤ e) (hem : ¬(e = 2 ∧ m = 0)) :
    (∀ d, IsDegrees (Wg (n := m + 2) LinearMap.id e True) d → ∃ ρ : Equiv.Perm (Fin (m + 2)), ∀ i, d (ρ i) = if (i : ℕ) = m + 1 then m + 2 else (i + 1) * e) ∧
    (∀ ds, IsCodegrees (Wg (n := m + 2) LinearMap.id e True) ds → ∃ ρ : Equiv.Perm (Fin (m + 2)), ∀ i, ds (ρ i) = if (i : ℕ) = m + 1 then (m + 1) * e - (m + 2) else (m - i) * e) ∧
    (∀ i : Fin (m + 2), (if (i : ℕ) = m + 1 then m + 2 else (i + 1) * e) + (if (i : ℕ) = m + 1 then (m + 1) * e - (m + 2) else (m - i) * e) = (m + 1) * e) ∧
    IsDuality (Wg (n := m + 2) LinearMap.id e True) ((m + 1) * e)
```

Differences and notes:

- Reader: `table_A` SAME. `table_B` SAME. `table_C` SAME.
- The lists hold up to order. The article of Orlik and Solomon is not used.

## Section 13.3: the group G(2,2,2)

Printed text:

> The group $G(2,2,2)$ is left out because it is reducible.

Status: proved. Lean: `StrongParking.TextReducible.G222_reducible` (file `Remarks/TextReducible.lean`).

Formal text:

```lean
theorem G222_reducible :
    (∀ g ∈ Wg (n := 2) (N := 2) LinearMap.id 2 True, ∀ x ∈ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)}, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x ∈ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)}) ∧
    Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)} ≠ ⊥ ∧ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)} ≠ ⊤ ∧
    ¬ IsFinIrr (Wg (n := 2) (N := 2) LinearMap.id 2 True)
```

Differences and notes:

- Reader: `G222_reducible` SAME.
- The invariant subspace is the line of the vector `(1,1)`.

## Section 13.3: the only map with these speeds

Printed text:

> Let $F \colon V \to \mathbb C^n$ be the finite map of Lemma 5.1, whose coordinates are the elementary symmetric functions of the roots of $\pi(x)$. By (5.8) each root $t$ of $\pi(x)$ moves with the speed $ht^{k+1}$ if $x$ moves with the velocity $\Theta(x)$. As $F$ is finite, $dF_x$ is invertible for $x$ in a dense open set. So $\Theta$ is the only polynomial map $V \to V$ with this property, and it is enough to have the property for $x$ in a dense set.

Status: proved. Lean: `StrongParking.TextClaims.only_map` (file `Remarks/TextOnlyMap.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem only_map (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) {k : ℕ} (hk : 1 ≤ k)
    {A : Set (Fin n → ℂ)} (hA : Dense A) (T : Fin n → MvPolynomial (Fin n) ℂ) :
    (∀ x ∈ A, ∀ t, IsRts last M0 M1 (Pm f x) t →
      dT (Ff f Λ) x *ᵥ Pm T x = fun i : Fin n => ∑ j, ((h : ℂ) * t j ^ (k + 1)) * eval t (pderiv j (esymm (Fin n) ℂ ((i : ℕ) + 1)))) ↔
    ∀ x, Pm T x = Theta f θ last h M0 M1 k x
```

Differences and notes:

- Reader: `only_map` SAME. The map F is a hypothesis here (IsLL); Lemma 5.1 gives it.
- The speeds are stated through the elementary symmetric functions of the roots, that is, through the coordinates of `F`. Where the roots are different this is the same as the speeds of the single roots.

## Section 13.3: other basic invariants

Printed text:

> We now show that $\Theta$ depends on the choice of the basic invariants only through a factor. Let $f'_1, \ldots, f'_n$ be other basic invariants. By Lemma 4.2, $d_i < h$ for $i < n$, so $f'_i$ is a polynomial in $f_1, \ldots, f_{n-1}$ for $i < n$, and $f'_n = \lambda f_n + p(f_1, \ldots, f_{n-1})$ with $\lambda \in \mathbb C^*$. Hence the lines in the direction $e_n$ are the same for both choices, and each root $t$ of $\pi(x)$ is replaced by $\lambda t$. If $x$ moves with the velocity $\lambda^k\Theta(x)$, then $\lambda t$ moves with the speed $\lambda^{k+1}ht^{k+1} = h(\lambda t)^{k+1}$. Therefore $\Theta$ is replaced by $\lambda^k\Theta$.

Status: proved. Lean: `StrongParking.TextClaims.change_invariants` (file `Remarks/TextChangeInvariants.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
theorem change_invariants (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {f' : Fin n → MvPolynomial (Fin n) ℂ} {d' : Fin n → ℕ} {θ' : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds' : Fin n → ℕ}
    {last' : Fin n} {h' : ℕ} {M0' M1' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (S' : Setting W f' d' θ' ds' last' h') (hM' : IsPencil f' θ' last' M0' M1') :
    last' = last ∧ h' = h ∧ ∃ (p : Fin n → MvPolynomial (Fin n) ℂ) (l : ℂ), l ≠ 0 ∧ (∀ i, NoLast last (p i)) ∧ (∀ i, i ≠ last → f' i = aeval f (p i)) ∧ f' last = C l * f last + aeval f (p last) ∧
      (∀ x t, IsRt W f last (Pm f x) t ↔ IsRt W f' last' (Pm f' x) (l * t)) ∧
      ∀ k x, Theta f' θ' last' h' M0' M1' k x = l ^ k • Theta f θ last h M0 M1 k x
```

Differences and notes:

- Reader: `change_invariants` SAME.

## Text after Proposition 13.3

Printed text:

> In (A) a point $x$ is a fixed point of $\Theta$ if and only if every critical value $b$ of $\chi$ satisfies $b = 0$ or $(-b)^k = 1$ (Proposition 5.7). [...] For every $k$ the condition on the critical values holds for exactly $(kh+1)^{h-1}$ points $x \in V$, that is, for this number of ordered tuples of zeros, by Theorem 3.1 and Proposition 5.9. [...] For $h = 3$ and $k = 1$ the map of Section 13.2 is $27$ times the map in (A), because its invariant is $-(z^3+w^3) = -27p_3 = 27\chi(0)$. For $n = 2$ the group $G(m,m,2)$ is $I_2(m)$ in the coordinates of Section 13.1, and (C) and Proposition 13.1 give the same map.

Status: proved. Lean: `StrongParking.TextClaims.fixed_iff_critical`, `StrongParking.TextClaims.factor_27`, `StrongParking.TextClaims.case_C_two` (files `Remarks/TextCaseA.lean`, `Remarks/TextDihedral.lean`).

Formal text:

```lean
noncomputable def Chi {N : ℕ} (y : Fin N → ℂ) : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (y i))
```

Formal text:

```lean
theorem fixed_iff_critical {n : ℕ} {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0)
    {f θ d ds last h} {σ : Equiv.Perm (Fin n)} {M0 M1} (S : Setting (Wg φ 1 False) f d θ ds last h) (hσ : (σ last : ℕ) = 0)
    (hf : ∀ x j, eval x (f j) = (Chi (φ x)).coeff (σ j)) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) :
    (∀ x, Theta f θ last h M0 M1 k x = x ↔ ∀ y, (∃ c, (Polynomial.derivative (Chi (φ x))).eval c = 0 ∧ (Chi (φ x)).eval c = y) → y = 0 ∨ (-y) ^ k = 1) ∧
    h = n + 1 ∧ {x | Theta f θ last h M0 M1 k x = x}.ncard = (k * h + 1) ^ (h - 1)
```

Formal text:

```lean
theorem factor_27 {φ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0)
    {f θ d ds last h} {σ : Equiv.Perm (Fin 2)} {M0 M1} (S : Setting (Wg φ 1 False) f d θ ds last h) (hσ : (σ last : ℕ) = 0)
    (hf : ∀ x j, eval x (f j) = (Chi (φ x)).coeff (σ j)) (hM : IsPencil f θ last M0 M1) (x : Fin 2 → ℂ) :
    TA (φ x) = (27 : ℂ) • φ (Theta f θ last h M0 M1 1 x) ∧ -(zw (φ x) 0 ^ 3 + zw (φ x) 1 ^ 3) = 27 * (Chi (φ x)).eval 0
```

Formal text:

```lean
variable {m : ℕ}
theorem case_C_two (hm : 3 ≤ m) : Wg (n := 2) LinearMap.id m True = Dih m ∧
    ∀ f d θ ds last h (σ : Equiv.Perm (Fin 2)) M0 M1, Setting (Wg (n := 2) LinearMap.id m True) f d θ ds last h → (σ last : ℕ) = 1 →
      (∀ x j, eval x (f j) = if (σ j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ m))).coeff (σ j)) → IsPencil f θ last M0 M1 →
      ∀ N0 N1, IsPencil (fD m) (θD m) 1 N0 N1 → h = m ∧ ∀ k x, Theta f θ last h M0 M1 k x = Theta (fD m) (θD m) 1 m N0 N1 k x
```

Differences and notes:

- Reader: `fixed_iff_critical` SAME. `factor_27` SAME, together with A2_formulas. `case_C_two` SAME.
- `V` is given by an injective linear map onto the hyperplane of the sum 0, as in Proposition 13.3.
- The statement that `27 χ(0)` is the invariant of Section 13.2 uses `A2_formulas`.

## Section 14.1: the weak form

Printed text:

> The second statement is the weak form, which compares only characters. It says that two modules over $W \times C_{kh}$ are isomorphic: the permutation module of $\mathrm{Park}_c(k)$, and the algebraic side $\mathbb C[V]/(\theta_1, \ldots, \theta_n)$, where $\theta_1, \ldots, \theta_n$ are the coordinates of a system. For real $W$ the weak form is the count of the fixed elements in Theorem 1.1(3). The generator of the cyclic group can multiply a polynomial of degree $a$ by $\omega^{a}$ or by $\omega^{-a}$. For real $W$ the statement does not depend on this choice. [...]

Status: proved. Lean: `StrongParking.TextWeakForm.weak_form` (file `Remarks/TextWeakForm.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem weak_form (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : IsSys W ((m + 1) * orderOf c + 1) T) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (A : Representation ℂ (W × Multiplicative (ZMod ((m + 1) * orderOf c))) (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)))
      (B : Representation ℂ (W × Multiplicative (ZMod ((m + 1) * orderOf c))) (C86.RPark W c (m + 1) →₀ ℂ)),
      (∀ (w : W) (j : ℤ) (p : MvPolynomial (Fin n) ℂ), A (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (subst w (omR c m ^ (ε * j)) p)) ∧
      (∀ (w : W) (j : ℤ) (a : C86.RPark W c (m + 1)), ∃ ha : lact w ((rot c ^ j) a.1) ∈ C86.RPark W c (m + 1),
        B (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) (Finsupp.single a 1) = Finsupp.single ⟨_, ha⟩ 1) ∧
      (∀ (w : W) (j : ℤ), A.character (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) =
        (((m + 1) * orderOf c + 1 : ℕ) : ℂ) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j)) ∧
      (∀ (w : W) (j : ℤ), B.character (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) =
        (Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} : ℂ)) ∧
      (Nonempty (Representation.Equiv A B) ↔ ∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} =
        ((m + 1) * orderOf c + 1) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j)) ∧
      Nonempty (Representation.Equiv A B)
```

Differences and notes:

- Reader: `weak_form` STRONGER: for each system and both signs the two modules are isomorphic if and only if the count of Theorem 1.1(3) holds, as printed; it says also that they are isomorphic. The system is a hypothesis; that one exists is Theorem 1.1(1).
- `A` is the action on the quotient ring and `B` the permutation module of the parking functions. `ε = 1` and `ε = -1` are the two printed conventions for the generator.
- Not stated: the last clause of the paragraph, that for complex groups the paper reports the statement with the action of the cited source, and the table of the known cases. They report the literature.

## Section 15.2: the fixed points of the reduced systems are a covering

Printed text:

> By Theorem 8.7 the reduced systems form a connected space, and their fixed points form a finite covering of it.

Status: proved. Lean: `StrongParking.GapCovering.reduced_family` (file `Remarks/ReducedSystemsCovering.lean`).

Formal text:

```lean
variable {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ)
noncomputable def coefs : EqMaps W D →ₗ[ℂ] (Fin n × (Fin n →₀ ℕ) → ℂ) where
  toFun T := fun q => (T.1 q.1).coeff q.2
  map_add' _ _ := by funext q; simp
  map_smul' _ _ := by funext q; simp
abbrev Family : Type := {q : RedSys W D × (Fin n → ℂ) // q.2 ∈ VT q.1.1.1}
def proj (q : Family W D) : RedSys W D := q.1.1
variable {W D}
variable (W D) in
theorem reduced_family (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) (m : ℕ) :
    ConnectedSpace (RedSys W ((m + 1) * h + 1)) ∧ IsCoveringMap (proj W ((m + 1) * h + 1)) ∧
    ∀ T : RedSys W ((m + 1) * h + 1), (proj W ((m + 1) * h + 1) ⁻¹' {T}).Finite ∧ (proj W ((m + 1) * h + 1) ⁻¹' {T}).ncard = ((m + 1) * h + 1) ^ n
```

Differences and notes:

- Reader: SAME. Each fibre has `(kh+1)^n` points.
- The topology on the systems is that of the coefficients: it is induced by the map `coefs`. The sentences after it, on the monodromy group, are not stated; the question itself is open.

## Appendix A: (A.1)

Printed text:

> So Proposition 7.5 gives, for every $k \ge 1$ and all $v_0, \ldots, v_k \in W$ with $v_0v_1 \cdots v_k = c$,
>
> $$\sum_i \operatorname{rk}(1-v_i) = n \iff \sum_i \ell(v_i) = n, \quad \text{and then all } \ell(v_i) = \operatorname{rk}(1-v_i) .$$

Status: proved. Lean: `StrongParking.TextOrders.rank_length` (file `Remarks/TextOrders.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem rank_length (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W} (hc : IsRegEl c ρ) :
    (rlen c = n ∧ (1 - mat c).rank = n) ∧
    ∀ (k : ℕ) (v : Fin (k + 1) → W), (List.ofFn v).prod = c →
      (∑ i, (1 - mat (v i)).rank = n ↔ ∑ i, rlen (v i) = n) ∧
      (∑ i, (1 - mat (v i)).rank = n → ∀ i, rlen (v i) = (1 - mat (v i)).rank)
```

Differences and notes:

- Reader: `rank_length` STRONGER: the equivalence and "then all lengths are the ranks", for every c of Appendix A; also k = 0 and l(c) = rk(1-c) = n.
- `rlen` is the reflection length. Appendix A takes `c` with a regular eigenvector whose eigenvalue is a primitive root of unity of order `h`; `ρ` is this eigenvalue.

## Appendix A: the reflections of a factorization of c generate W

Printed text:

> For $p = c$ its proof shows that $W$ is generated by $n$ reflections.
>
> [...]
>
> For $p=c$ we have $m=n$ and $X=0$ by Lemma 4.8(4), so these $n$ reflections generate $W$.

Status: proved. Lean: `StrongParking.GapGenerated.every_factorization` (file `Remarks/GeneratedByNReflections.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
theorem every_factorization (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W} (hc : IsRegEl c ρ) :
    (∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c) ∧
    ∀ t : Fin n → W, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = c → Subgroup.closure (Set.range t) = ⊤
```

Differences and notes:

- Reader: STRONGER. It holds for each factorization of `c` into `n` reflections, and it says that there is one.
- That `X = 0` is a citation of Lemma 4.8 (4) and is not a clause.

## Section B.1: the flats and the form

Printed text:

> Every flat is the complexification of a real space, so $(\cdot,\cdot)$ is nondegenerate on it. For $y \in V$ the group $W_y$ is generated by the reflections whose mirrors contain $y$, so $V^{W_y}$ is the smallest flat that contains $y$.

Status: proved. Lean: `StrongParking.TextFlats.form_flat`, `StrongParking.TextFlats.smallest_flat` (file `Remarks/TextFlats.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
theorem form_flat {X : Submodule ℂ (Fin n → ℂ)} (hX : IsFlat (cx W) X) :
    X = Submodule.span ℂ ((fun (v : Fin n → ℝ) (i : Fin n) => (v i : ℂ)) '' {v | (fun i => (v i : ℂ)) ∈ X}) ∧
    (∀ x ∈ X, (∀ y ∈ X, x ⬝ᵥ y = 0) → x = 0) ∧
    ∀ (w : cx W) (x y : Fin n → ℂ), (mat w *ᵥ x) ⬝ᵥ (mat w *ᵥ y) = x ⬝ᵥ y
theorem smallest_flat (hW : NCCount.IsFinIrrRefl W) (y : Fin n → ℂ) :
    (∀ w : cx W, w ∈ Subgroup.closure {r : cx W | IsRefl r ∧ y ∈ fixSp r} ↔ mat w *ᵥ y = y) ∧
    IsFlat (cx W) (VW (cx W) y) ∧ y ∈ VW (cx W) y ∧ ∀ X, IsFlat (cx W) X → y ∈ X → VW (cx W) y ≤ X
```

Differences and notes:

- Reader: `form_flat` STRONGER: every n and every group W of isometries, and also the invariance of the form. `smallest_flat` STRONGER: every n >= 1; the paper needs n >= 3.
- The form is the dot product of `ℂ^n`. `VW (cx W) y` is `V^{W_y}`.

## Section B.1: the facts (R1) to (R4)

Printed text:

> (R1) An invariant quadratic form is unique up to a factor, and $d_i + d_{n+1-i} = h+2$ (Section 3.3), so $2 = d_1 < d_2$ and $d_{n-1} < d_n = h$. We put $d := d_2 \ge 3$. As $n \ge 3$, we have $kh + 2 \ge h + 2 = d_2 + d_{n-1} \ge 2d$. An invariant of degree less than $d$ is a multiple of a power of $f_1$. There is no invariant of degree $1$ except $0$.
>
> (R2) Every element of $\mathcal A$ is $T = \sum_i g_i\operatorname{grad} f_i$ with invariants $g_i$ that are $0$ or of degree $kh + 2 - d_i$ (Section 3.3).
>
> (R3) For $y \in V$ the vectors $\operatorname{grad} f_1(y), \ldots, \operatorname{grad} f_n(y)$ span $V^{W_y}$ (Lemma 4.1(1)), so $T(y) \in V^{W_y}$ for every $T \in \mathcal A$.
>
> (R4) Let $T$ be a system and $T(v) = \lambda v$ with $v \ne 0$. Then $\lambda \ne 0$. For $s^{kh} = \lambda^{-1}$ the point $sv$ is a fixed point, and $dT(sv) = \lambda^{-1}dT(v)$, so if $\lambda$ is an eigenvalue of $dT(v)$, then $T$ is not reduced.

Status: proved. Lean: `StrongParking.TextFacts.facts_one`, `StrongParking.TextFacts.facts_two`, `StrongParking.TextFactThree.facts_three`, `StrongParking.TextFacts.facts_four` (files `Remarks/TextFacts.lean`, `Remarks/TextFactThree.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem facts_one (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hn : 3 ≤ n) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    (∀ i, d i + d (Fin.rev i) = orderOf c + 2) ∧
    d ⟨0, by omega⟩ = 2 ∧ (∀ i : Fin n, 1 ≤ i.1 → 2 < d i) ∧
    d ⟨n - 1, by omega⟩ = orderOf c ∧ (∀ i : Fin n, i.1 < n - 1 → d i < orderOf c) ∧
    2 * d ⟨1, by omega⟩ ≤ orderOf c + 2 ∧
    ∀ (g : MvPolynomial (Fin n) ℂ) (m : ℕ), g.IsHomogeneous m → (∀ (w : cx W) x, eval (mat w *ᵥ x) g = eval x g) →
      (m = 1 → g = 0) ∧ (m = 2 → ∃ a, g = C a * ∑ i, X i ^ 2) ∧
      (m < d ⟨1, by omega⟩ → ∃ a, g = C a * (∑ i, X i ^ 2) ^ (m / 2) ∧ (Odd m → a = 0))
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem facts_two (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (k : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : T ∈ GSTRONG.HomW W (k * orderOf c + 1)) :
    ∃ g : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, (g i).IsHomogeneous (k * orderOf c + 2 - d i)) ∧
      (∀ i (w : cx W) x, eval (mat w *ᵥ x) (g i) = eval x (g i)) ∧ ∀ s, T s = ∑ i, g i * pderiv s (f i)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem facts_four (hW : NCCount.IsFinIrrRefl W) {k : ℕ} (hk : 1 ≤ k) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PaperP.IsSys W (k * orderOf c + 1) T)
    {v : Fin n → ℂ} (hv : v ≠ 0) {l : ℂ} (hl : (fun i => eval v (T i)) = l • v) :
    l ≠ 0 ∧ (∃ s : ℂ, s ^ (k * orderOf c) = l⁻¹) ∧
    (∀ s : ℂ, s ^ (k * orderOf c) = l⁻¹ → (fun i => eval (s • v) (T i)) = s • v ∧ Printed.dT T (s • v) = l⁻¹ • Printed.dT T v) ∧
    ((∃ u : Fin n → ℂ, u ≠ 0 ∧ Printed.dT T v *ᵥ u = l • u) → ¬ PaperP.Reduced T)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem facts_three (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (y : Fin n → ℂ) :
    Submodule.span ℂ (Set.range fun (i : Fin n) (s : Fin n) => eval y (pderiv s (f i))) = VW (cx W) y ∧
    ∀ (N : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ), T ∈ GSTRONG.HomW W N → (fun s => eval y (T s)) ∈ VW (cx W) y
```

Differences and notes:

- Reader: `facts_one` SAME. `facts_two` STRONGER: also k = 0, every rank and every system of basic invariants. `facts_three` STRONGER: `T` has any degree, not only `kh + 1`, and the rank is any. `facts_four` STRONGER: c is any element, and n any rank.
- The step `kh + 2 ≥ h + 2` of (R1) is not written out.

## Section B.2: an invariant of degree three

Printed text:

> Let $n \ge 3$. If $h$ is odd, then $d_2 = 3$, that is, $W$ has an invariant of degree $3$ that is not $0$.
>
> [...] The Coxeter diagram is a tree, as the first part of the proof of Proposition 10.9 shows. It has a colouring in black and white such that neighbours have different colours. The product $c$ of all black reflections and all white reflections is a Coxeter element.
>
> [...]
>
> There are $n-1$ edges.
>
> [...]
>
> $$\operatorname{tr}(c^2) - \operatorname{tr}(c) = \sum_i (s_i-1)(s_i-2) + \sum_e b_e(b_e + 2l_e - 3) + 2\sum_{e \sim f} b_eb_f .$$
>
> As $n \ge 3$, we have $l_e \ge 1$ for every edge, so no term is negative, and $\operatorname{tr}(c^2) \ge \operatorname{tr}(c)$. If equality holds, then every $b_e \ne 0$ satisfies $b_e = 3 - 2l_e \le 1$, so every $b_e$ is $0$ or $1$.

Status: proved. Lean: `StrongParking.TextDiagram.diagram_tree`, `StrongParking.TextDiagram.black_white`, `AppendixB.trace_formula`, `AppendixB.trace_terms`, `AppendixB.degree_three`, `AppendixB.second_degree_three` (files `Remarks/TextDiagram.lean`, `Remarks/TextBlackWhite.lean`, `ShortProofs/AppendixBDegreeThree.lean`, `ShortProofs/AppendixBNotReduced.lean`).

Formal text:

```lean
def diagram (s : Fin n → W) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ 3 ≤ orderOf (s i * s j)
  symm := ⟨fun i j h => ⟨h.1.symm, by
    have h1 : SemiconjBy (s j) (s i * s j) (s j * s i) := by
      change s j * (s i * s j) = s j * s i * s j
      rw [mul_assoc]
    rw [← h1.orderOf_eq]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W}
theorem diagram_tree (hW : NCCount.IsFinIrrRefl W) (h : NCL.Sys W α s) :
    (diagram s).IsTree ∧
    (∀ i j, (diagram s).Adj i j ↔ i ≠ j ∧ ⟪α i, α j⟫ ≠ 0) ∧
    Nat.card (diagram s).edgeSet + 1 = n ∧
    ∃ black : Fin n → Prop, ∀ i j, (diagram s).Adj i j → (black i ↔ ¬ black j)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}
theorem trace_formula [Finite W] (h : Sys W α s) :
    (cmat (List.ofFn s).prod.1 * cmat (List.ofFn s).prod.1).trace - (cmat (List.ofFn s).prod.1).trace =
      ((∑ i, ((deg h i : ℝ) - 1) * (deg h i - 2)
        + (∑ i, ∑ j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3)) / 2
        + ∑ i, ∑ j, ∑ k, (if j = k then 0 else be h i j * be h i k) : ℝ) : ℂ)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}
theorem trace_terms [Finite W] (h : Sys W α s) (hW : IsFinIrrRefl W) (hn : 3 ≤ n) :
    0 ≤ (∑ i, ((deg h i : ℝ) - 1) * (deg h i - 2)
        + (∑ i, ∑ j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3)) / 2
        + ∑ i, ∑ j, ∑ k, (if j = k then 0 else be h i j * be h i k) : ℝ) ∧
    ((∑ i, ((deg h i : ℝ) - 1) * (deg h i - 2)
        + (∑ i, ∑ j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3)) / 2
        + ∑ i, ∑ j, ∑ k, (if j = k then 0 else be h i j * be h i k) : ℝ) ≤ 0 →
      ∀ i j, be h i j = 0 ∨ be h i j = 1)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}
theorem degree_three [Fintype W] (h : Sys W α s) (hW : IsFinIrrRefl W) (hn : 3 ≤ n) {D : Dat (Fin n) W} (hρ : D.ρ = matH W)
    (hc : D.c = (List.ofFn s).prod) (hodd : Odd D.h) : ∃ j, D.d j = 3
```

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Fintype W] {c : W} {m : ℕ}
theorem second_degree_three (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {D : Dat (Fin n) W} (hDc : D.c = c) (hρ : D.ρ = matH W)
    (hh : Odd D.h) {o : Fin n} (hmin : ∀ i, i ≠ D.one → D.d o ≤ D.d i) (hd3 : 3 ≤ D.d o) : D.d o = 3
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W}
theorem black_white (hW : NCCount.IsFinIrrRefl W) (h : NCL.Sys W α s) {black : Fin n → Prop} (hb : ∀ i j, (diagram s).Adj i j → (black i ↔ ¬ black j))
    {B B' : List (Fin n)} (h1 : B.Nodup) (h2 : ∀ i, i ∈ B ↔ black i) (h3 : B'.Nodup) (h4 : ∀ i, i ∈ B' ↔ ¬ black i) :
    NCCount.IsCoxeterElt W ((B.map s).prod * (B'.map s).prod) ∧
    (∀ i j, (black i ↔ black j) → s i * s j = s j * s i) ∧
    ∀ D D' : List (Fin n), D.Nodup → (∀ i, i ∈ D ↔ black i) → D'.Nodup → (∀ i, i ∈ D' ↔ ¬ black i) → (D.map s).prod * (D'.map s).prod = (B.map s).prod * (B'.map s).prod
```

Differences and notes:

- Reader: `diagram_tree` SAME. `black_white` STRONGER: every rank (the paper has n >= 3), every colouring in which neighbours have different colours, and also the independence of the order. That the diagram is a tree and has such a colouring is TextDiagram.diagram_tree. `trace_formula` STRONGER. `trace_terms` SAME. `degree_three` SAME. `second_degree_three` SAME.
- `diagram_tree` is proved with one sum over all nodes; the paper uses the sum over the nodes of a circuit.
- `trace_formula` holds for the product of the simple reflections in each order.
- The separate formulas for `tr(c)` and `tr(c^2)` and the integral matrices are steps of the proof only.
- `trace_terms`, `degree_three` and `second_degree_three` take the data record `NCL.Dat`; `StrongParking.TextRecord.record_exists` says that it exists.

## Section B.3: linear spaces without a system

Printed text:

> For a linear subspace $\mathcal H$ of $\mathcal A$ and $y \in V$ put $\mathcal H(y) := \{T(y) : T \in \mathcal H\}$. Suppose that $\mathcal H$ contains no system. So every element of $\mathcal H$ has a nonzero zero. The set
>
> $$\{(T,[y]) \in \mathcal H \times \mathbb P(V) : T(y) = 0\}$$
>
> is closed, and its projection to $\mathcal H$ is closed and onto. As $\mathcal H$ is irreducible, this set has an irreducible component $\mathcal I$ with the image $\mathcal H$. Let $\mathcal K \subseteq V$ be the irreducible cone over the closure of the image of $\mathcal I$ in $\mathbb P(V)$. So every element of $\mathcal H$ has a zero in $\mathcal K \setminus \{0\}$. The cone $\mathcal K$ has the following properties.
>
> (1) *Dimension.* *For general $y \in \mathcal K$ we have $\dim\mathcal K \ge 1 + \dim\mathcal H(y)$.*
>
> [...]
>
> (2) *Gradients.* *If $\mathcal H$ consists of gradients of invariants, then $(S(y),y) = 0$ for all $S \in \mathcal H$ and $y \in \mathcal K$.*
>
> [...]
>
> (3) *Evaluation at a general point.* *Let $\mathcal B$ be a subspace of $\mathcal A$ that contains a system, and let $\mathcal H$ be the kernel of a linear form $\Upsilon \ne 0$ on $\mathcal B$. Then for general $y \in \mathcal K$ there is a vector $\nu \in V$ with $\Upsilon(T) = (\nu, T(y))$ for all $T \in \mathcal B$, and $\dim\mathcal K \ge \dim\mathcal B(y)$.*
>
> [...]
>
> (4) *Gradient systems.* *There is a system that is the gradient of an invariant of degree $kh+2$.*

Status: proved. Lean: `StrongParking.TextCone.cone_exists`, `AppendixB.gradient_system` (files `Remarks/TextCone.lean`, `ShortProofs/AppendixBLinearSpaces.lean`).

Formal text:

```lean
noncomputable def vals (H : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ)) (y : Fin n → ℂ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ {x | ∃ T ∈ H, x = fun i => eval y (T i)}
```

Formal text:

```lean
variable {n : ℕ}
theorem cone_exists (H : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ)) (m : ℕ) (hm : ∀ T ∈ H, ∀ i, (T i).IsHomogeneous m)
    (hno : ¬ ∃ T ∈ H, ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0) :
    ∃ (P : Ideal (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)), P.IsPrime ∧ (∀ y, y ∈ K ↔ ∀ g ∈ P, eval y g = 0) ∧ (∀ g, g ∈ P ↔ ∀ y ∈ K, eval y g = 0) ∧
      0 ∈ K ∧ (∀ y ∈ K, ∀ a : ℂ, a • y ∈ K) ∧
      (∀ T ∈ H, ∃ y ∈ K, y ≠ 0 ∧ ∀ i, eval y (T i) = 0) ∧
      (∀ y ∈ K, ((1 + finrank ℂ (vals H y) : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ P)) ∧
      ((∀ T ∈ H, ∃ p : MvPolynomial (Fin n) ℂ, p.IsHomogeneous (m + 1) ∧ ∀ i, T i = pderiv i p) → ∀ T ∈ H, ∀ y ∈ K, (fun i => eval y (T i)) ⬝ᵥ y = 0) ∧
      ∀ (B : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ)) (Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ), (∀ T ∈ B, ∀ i, (T i).IsHomogeneous m) →
        (∀ T, T ∈ H ↔ T ∈ B ∧ Υ T = 0) → (∃ T ∈ B, Υ T ≠ 0) → (∃ T ∈ B, ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0) →
        (∃ b, b ∉ P ∧ ∀ y ∈ K, eval y b ≠ 0 → ∃ ν : Fin n → ℂ, ∀ T ∈ B, Υ T = ν ⬝ᵥ fun i => eval y (T i)) ∧
        ∀ y ∈ K, ((finrank ℂ (vals B y) : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ P)
```

Formal text:

```lean
variable {n : ℕ}
theorem gradient_system {W : Type} [Group W] [Fintype W] (D : Dat (Fin n) W) {M : ℕ} (hM : 1 ≤ M) :
    ∃ f ∈ Inv D.p (M*D.h+2), IsSys (gr f)
```

Differences and notes:

- Reader: `cone_exists` STRONGER: the bounds hold at each y in K, and H need not be equivariant. Statement (4) of Section B.3 is not in it; it is AppendixB.gradient_system. `gradient_system` STRONGER.
- `cone_exists` has the cone and (1) to (3). `gradient_system` is (4).
- The dimension of `K` is the transcendence degree of its coordinate ring.
- The incidence component of the print is not in the statement.

## Section B.3: gradients

Printed text:

> Let $Q$ be an invariant of degree $kh+2$ whose gradient is a system. By Bézout's theorem the quotient of $\mathbb C[V]$ by the partial derivatives of $Q$ has the dimension $(kh+1)^n$. The system $\Theta$ is not a gradient in general. For $W = S_3$ and $k = 1$ it is $(z^4+3zw^3,\ w^4+3z^3w)$ by Example 5.10. The invariant form is a multiple of $zw$, so a gradient has the form $(\partial Q/\partial w,\ \partial Q/\partial z)$ up to a factor, and the derivative of its first coordinate by $z$ is the derivative of its second coordinate by $w$. But for $\Theta$ these derivatives are $4z^3+3w^3$ and $4w^3+3z^3$.

Status: proved. Lean: `StrongParking.NewRemarks.milnor`, `StrongParking.NewRemarks.not_gradient` (file `Remarks/LoopGradientMilnor.lean`), `StrongParking.GapTheta.theta_not_gradient` (file `Remarks/ThetaNotGradient.lean`), `StrongParking.GapGradient.gradient` (file `Remarks/GradientCriticalPoints.lean`).

Formal text:

```lean
variable {n : ℕ}
theorem milnor {D : ℕ} (hD : 1 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) ∧ Module.finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) = D ^ n
theorem not_gradient {T : Fin 2 → MvPolynomial (Fin 2) ℂ} (h0 : T 0 = X 0 ^ 4 + 3 * X 0 * X 1 ^ 3) (h1 : T 1 = X 1 ^ 4 + 3 * X 0 ^ 3 * X 1) :
    ¬ ∃ P : MvPolynomial (Fin 2) ℂ, T 0 = pderiv 1 P ∧ T 1 = pderiv 0 P
```

Formal text (`Remarks/ThetaNotGradient.lean`):

```lean
theorem theta_not_gradient {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB0 : B ≠ 0) (hB : ∀ (g : Dih 3) (x y : Fin 2 → ℂ), (mat g *ᵥ x) ⬝ᵥ (B *ᵥ (mat g *ᵥ y)) = x ⬝ᵥ (B *ᵥ y)) :
    ¬ ∃ Q : MvPolynomial (Fin 2) ℂ, ∀ (x : Fin 2 → ℂ) (i : Fin 2), (B *ᵥ Theta (fD 3) (θD 3) 1 3 M0 M1 1 x) i = eval x (pderiv i Q)
```

Formal text (`Remarks/GradientCriticalPoints.lean`):

```lean
variable {n : ℕ}
theorem gradient {D : ℕ} (hD : 1 ≤ D) {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous (D + 1)) (h0 : ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i P) = 0) → x = 0) :
    (∀ x : Fin n → ℂ, eval x P = 0 → ∀ j, x j ≠ 0 → ∃ i, i ≠ j ∧ eval x (pderiv i P) ≠ 0) ∧
    {x : Fin n → ℂ | ∀ i, eval x (pderiv i P) = 0} = {0} ∧
    (mlt (fun i => pderiv i P) 0 = D ^ n ∧ finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range fun i => pderiv i P)) = D ^ n) ∧
    ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i P) = x i) ↔ ∀ i, eval x (pderiv i (P - C (1 / 2) * ∑ j, X j ^ 2)) = 0
```

Differences and notes:

- Reader: `milnor` STRONGER: any n forms of a degree D >= 1 with the only common zero 0; the paper needs D = kh+1 and partial derivatives. `not_gradient` SAME. `theta_not_gradient` SAME: it is about the system `Θ` of `S_3` for `k = 1` itself, for each invariant bilinear form that is not 0. The printed formula of `Θ` is Example 5.10.
- `milnor` is applied to the partial derivatives of `Q`, with `D = kh + 1`.
- `z` is `X 0`, and `w` is `X 1`. A constant factor of the gradient can be put into the polynomial `P` of `not_gradient`.
- Reader: `gradient` STRONGER for the dimension of the quotient. The smooth hypersurface, the local ring at 0 and the critical points are not printed. The part on `S_3` is in `not_gradient` and `theta_not_gradient`.

## Section B.4: the line of an end node

Printed text:

> The Coxeter diagram is a tree with $n \ge 3$ nodes, so it has an end node, that is, a node with only one neighbour. We fix an end node and a vector $v \in V_\mathbb R$ with $(v,v) = 1$ that is orthogonal to the simple roots of the other nodes. These simple roots are a basis of the orthogonal complement $v^\perp \subset V$.
>
> [...]
>
> The group $P$ acts irreducibly on $v^\perp$. [...] The diagram without the end node is connected, so $S = v^\perp$.
>
> Let $T \colon V \to V$ be homogeneous and equivariant, of any degree. Then $T(v)$ is fixed by $P$, so $T(v) = \lambda v$. The endomorphism $dT(v)$ commutes with $P$, and $v^\perp$ is irreducible and not trivial. So $dT(v)$ maps $v^\perp$ to itself, and it is a scalar $\mu$ there by Schur's lemma. Put
>
> $$\Upsilon(T) := \mu - \lambda, \qquad \varepsilon(p) := \Upsilon(\operatorname{grad} p) \quad \text{for an invariant } p .$$
>
> [...]
>
> Hence for invariants $p$ and $p'$
>
> $$\Upsilon(p'\operatorname{grad} p) = p'(v)\,\varepsilon(p), \qquad \varepsilon(p'p) = p'(v)\,\varepsilon(p) + p(v)\,\varepsilon(p') .$$
>
> As $\operatorname{grad} f_1(x) = 2x$, $\varepsilon(f_1) = 0$. As $f_1(v) = 1$, we get $\varepsilon(f_1^m) = 0$ and $\varepsilon(f_1^mp) = \varepsilon(p)$ for $m \ge 0$.

Status: proved. Lean: `AppendixB.perp_irreducible`, `StrongParking.TextHarmonic.ups_exists`, `StrongParking.TextHarmonic.product_rules`, `StrongParking.TextEndNode.end_node_exists`, `StrongParking.TextEndNode.scalars_exist`, `StrongParking.TextDiagram.diagram_tree`, `StrongParking.TextDiagram.without_end` (files `ShortProofs/AppendixBEndNode.lean`, `Remarks/TextHarmonic.lean`, `Remarks/TextEndNode.lean`, `Remarks/TextDiagram.lean`, `Remarks/TextBlackWhite.lean`).

Formal text:

```lean
variable {n : ℕ}
variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} [Fintype W] {D : Dat (Fin n) W} {a t : Fin n}
theorem perp_irreducible (h : Sys W α s) (hW : IsFinIrrRefl W) (hρ : D.ρ = matH W) (ha : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0)
    (S : Submodule ℂ (Fin n → ℂ)) (h0 : ∀ z ∈ S, oc α a ⬝ᵥ z = 0) (hS : ∀ j, j ≠ a → ∀ z ∈ S, D.act (s j) z ∈ S)
    {z0 : Fin n → ℂ} (hz0 : z0 ∈ S) (hne : z0 ≠ 0) {z : Fin n → ℂ} (hz : oc α a ⬝ᵥ z = 0) : z ∈ S
```

Formal text:

```lean
noncomputable def grad (p : MvPolynomial (Fin n) ℂ) : Fin n → MvPolynomial (Fin n) ℂ := fun j => pderiv j p
```

Formal text:

```lean
noncomputable def f1 (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, X i ^ 2
```

Formal text:

```lean
def IsUps (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n))
    (E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ T, Equivar W T → ∀ l m, Scalars (cv v) T l m → E T = m - l
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem ups_exists (H : EndNode W α s a t v) : ∃ E, IsUps W v E
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem product_rules (H : EndNode W α s a t v) {E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ} (hE : IsUps W v E) :
    (∀ p p' : MvPolynomial (Fin n) ℂ, ∀ k k', p.IsHomogeneous k → p'.IsHomogeneous k' → Invt W p → Invt W p' →
      E (fun j => p' * grad p j) = eval (cv v) p' * E (grad p) ∧
      E (grad (p' * p)) = eval (cv v) p' * E (grad p) + eval (cv v) p * E (grad p')) ∧
    E (grad (f1 n)) = 0 ∧ eval (cv v) (f1 n) = 1 ∧ (∀ m, E (grad (f1 n ^ m)) = 0) ∧
    ∀ (m : ℕ) (p : MvPolynomial (Fin n) ℂ) (k : ℕ), p.IsHomogeneous k → Invt W p → E (grad (f1 n ^ m * p)) = E (grad p)
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W}
theorem without_end (hW : NCCount.IsFinIrrRefl W) (h : NCL.Sys W α s) {a : Fin n} (ha : ∃! t, (diagram s).Adj a t) :
    ((diagram s).induce {i | i ≠ a}).Connected
```

Differences and notes:

- Reader: `perp_irreducible` SAME. `ups_exists` STRONGER: one linear form for the equivariant maps of all degrees. `product_rules` SAME. `end_node_exists` SAME for the end node and the vector `v`. `diagram_tree` WEAKER for this section: the tree is there; the end node is in `end_node_exists`; that the diagram without the end node is connected is in `without_end`. `scalars_exist` SAME. `without_end` STRONGER: any node with exactly one neighbour, in every rank. That an end node exists for n >= 3 is TextEndNode.end_node_exists.
- `end_node_exists` and `scalars_exist` have their statements in the entry on Section 1.7. `diagram_tree` has its statement in the entry on Section B.2.
- The diagram without the end node is the graph on the other nodes with the same edges.

## Section B.4: harmonic invariants and invariants of degree three

Printed text:

> There is a real invariant $F \ne 0$ of degree $d$ with $\Delta F = 0$. Indeed, $\Delta f_2$ is an invariant of degree $d-2$, so it is a multiple of a power of $f_1$ by (R1). As $\Delta f_1^m = 2m(2m+n-2)f_1^{m-1}$, $\Delta(f_1\Delta f_2) = d(d+n-2)\Delta f_2$. So we can take $F = f_2 - f_1\Delta f_2/(d(d+n-2))$. It is not $0$, because $f_2$ is not a polynomial in $f_1$.
>
> Let $F$ be any such invariant, and put $A := F(v)$. The second derivative of $F$ at $v$ is $d(d-1)A$ in the direction $v$, and it is a scalar $b$ on $v^\perp$. As $\Delta F = 0$, $b = -d(d-1)A/(n-1)$. As $\operatorname{grad} F(v) = dAv$,
>
> $$\varepsilon(F) = b - dA = -\frac{d(d+n-2)}{n-1}\,A .$$
>
> For $j \ge 0$ let $D^jF(x)$ be the tensor of the partial derivatives of $F$ of order $j$ at $x$ in orthonormal coordinates of $V_\mathbb R$. [...] Let $G_j(x)$ be the sum of the squares of the entries of $D^jF(x)$. This is a real invariant, of degree $2(d-j)$ for $j < d$. We show that $\varepsilon(G_1) \ne 0$ if and only if $A \ne 0$, and that in every case
>
> $$\varepsilon(G_j) \ne 0 \quad\text{for some } j \text{ with } 1 \le j \le d-2 .$$
>
> [...]
>
> Let $\psi \ne 0$ be a real invariant of degree $3$. Then $d = 3$, and $\Delta\psi = 0$ because $\Delta\psi$ is an invariant linear form. So the above holds for $F = \psi$. If $\psi(v) = 0$, then there is $m$ with $3 \le m < d = 3$, a contradiction. Therefore $\psi(v) \ne 0$, and $\varepsilon(\psi) \ne 0$ by (B.3).

Status: proved. Lean: `StrongParking.TextHarmonic.laplace_powers`, `StrongParking.TextHarmonic.harmonic_exists`, `StrongParking.TextHarmonic.harmonic_rules`, `StrongParking.TextHarmonic.cubic_rules` (file `Remarks/TextHarmonic.lean`).

Formal text:

```lean
noncomputable def lapl (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := ∑ i, pderiv i (pderiv i p)
```

Formal text:

```lean
noncomputable def pd : {j : ℕ} → (Fin j → Fin n) → MvPolynomial (Fin n) ℂ → MvPolynomial (Fin n) ℂ
  | 0, _, p => p
  | _ + 1, i, p => pd (Fin.tail i) (pderiv (i 0) p)
```

Formal text:

```lean
noncomputable def G (j : ℕ) (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := ∑ i : Fin j → Fin n, pd i p ^ 2
```

Formal text:

```lean
def RealPol (p : MvPolynomial (Fin n) ℂ) : Prop := ∀ m, (p.coeff m).im = 0
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem laplace_powers (H : EndNode W α s a t v) (m : ℕ) : lapl (f1 n ^ (m + 1)) = C (2 * (m + 1) * (2 * (m + 1) + n - 2) : ℂ) * f1 n ^ m
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem harmonic_exists (H : EndNode W α s a t v) (hn : 3 ≤ n) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    ∃ F : MvPolynomial (Fin n) ℂ, F.IsHomogeneous (d ⟨1, by omega⟩) ∧ Invt W F ∧ RealPol F ∧ F ≠ 0 ∧ lapl F = 0
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem harmonic_rules (H : EndNode W α s a t v) (hn : 3 ≤ n) {E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ} (hE : IsUps W v E)
    {F : MvPolynomial (Fin n) ℂ} {d : ℕ} (hd : 3 ≤ d) (hF : F.IsHomogeneous d) (hi : Invt W F) (hr : RealPol F) (h0 : F ≠ 0) (hl : lapl F = 0) :
    E (grad F) = -(d * (d + n - 2) / (n - 1) : ℂ) * eval (cv v) F ∧
    (∀ j, (G j F).IsHomogeneous (2 * (d - j)) ∧ Invt W (G j F) ∧ RealPol (G j F)) ∧
    (E (grad (G 1 F)) ≠ 0 ↔ eval (cv v) F ≠ 0) ∧
    ∃ j, 1 ≤ j ∧ j ≤ d - 2 ∧ E (grad (G j F)) ≠ 0
```

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}
theorem cubic_rules (H : EndNode W α s a t v) (hn : 3 ≤ n) {E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ} (hE : IsUps W v E)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) (hd : Monotone d)
    {ψ : MvPolynomial (Fin n) ℂ} (hψ : ψ.IsHomogeneous 3) (hi : Invt W ψ) :
    lapl ψ = 0 ∧ (ψ ≠ 0 → d ⟨1, by omega⟩ = 3 ∧ (RealPol ψ → eval (cv v) ψ ≠ 0 ∧ E (grad ψ) ≠ 0))
```

Differences and notes:

- Reader: `laplace_powers` SAME. `harmonic_exists` SAME. The formula for F is in the proof only. `harmonic_rules` STRONGER: each degree d >= 3, and the degree of G_j. `cubic_rules` SAME.
- `harmonic_rules` holds for each degree `d ≥ 3`, not only for `d = d_2`.
- The formula for `F` and the product formula for `ε(G_1)` are in the proofs only.

## Text after Proposition B.3: the bound with the number of the lines

Printed text:

> **(3)** Let $b$ be the number of lines $\mathbb C wv$ with $w \in W$. Then $b \ge n$. Every system $T \in \mathcal H_v$ has a fixed point $y = sv$ with $s \ne 0$. There are exactly $bkh$ distinct points $\omega^jwy$ with $w \in W$ and $j \in \mathbb Z$, each of them is a fixed point of $T$ of multiplicity at least $2^{n-1}$, and
>
> $$|V^T| \le (kh+1)^n - (2^{n-1}-1)\,bkh .$$
>
> [...] It remains to count the points $\omega^jwy$. The orbit $Wv$ spans $V$, so $b \ge n$. Let $T(v) = \lambda v$, so $\lambda \ne 0$. For $z \in \mathbb C$ we have $T(z\,wv) = \lambda z^{kh+1}\,wv$. So the fixed points of $T$ on the line $\mathbb C wv$ are $0$ and the $kh$ points $z\,wv$ with $\lambda z^{kh} = 1$. As $z = s$ is one solution, these are the points $\omega^jwy$ with $0 \le j < kh$. Two different lines have only $0$ in common, so there are $bkh$ points in all. The multiplicities of all fixed points add up to $(kh+1)^n$, and this gives the bound.

Status: proved. Lean: `StrongParking.LineBound.line_bound` (file `Remarks/LineCountBound.lean`), `StrongParking.GapLines.lines_points` (file `Remarks/PointsOnLines.lean`).

Formal text:

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
def lines (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (x : Fin n → ℂ) : Set (Submodule ℂ (Fin n → ℂ)) := {l | ∃ w : W, l = Submodule.span ℂ {C86.cM W w *ᵥ x}}
theorem line_bound {m : ℕ} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PARKSTRONG.Choice W c m T) {x : Fin n → ℂ} (hx0 : x ≠ 0)
    {l : ℂ} (h1 : ∀ i, eval x (T i) = l * x i) (h2 : ∀ u, x ⬝ᵥ u = 0 → ∀ i, NCL.de x u (T i) = l * u i) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * orderOf c)) :
    (∃ r : ℂ, r ≠ 0 ∧ r • x ∈ VT T ∧ (orb W ω (r • x)).ncard = (m + 1) * orderOf c * (lines W x).ncard ∧ ∀ y ∈ orb W ω (r • x), y ∈ VT T ∧ 2 ^ (n - 1) ≤ mult T y) ∧
    n ≤ (lines W x).ncard ∧ (VT T).ncard + (m + 1) * orderOf c * (lines W x).ncard * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n
```

Formal text (`Remarks/PointsOnLines.lean`):

```lean
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
theorem lines_points {m : ℕ} (hW : NCCount.IsFinIrrRefl W) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PARKSTRONG.Choice W c m T) {y : Fin n → ℂ} (hy0 : y ≠ 0) (hy : y ∈ VT T)
    {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * orderOf c)) :
    (∀ w : W, {x | x ∈ VT T ∧ x ≠ 0 ∧ x ∈ Submodule.span ℂ {C86.cM W w *ᵥ y}} = {x | ∃ j < (m + 1) * orderOf c, x = ω ^ j • (C86.cM W w *ᵥ y)} ∧
      {x | x ∈ VT T ∧ x ≠ 0 ∧ x ∈ Submodule.span ℂ {C86.cM W w *ᵥ y}}.ncard = (m + 1) * orderOf c) ∧
    (∀ l ∈ lines W y, ∀ l' ∈ lines W y, l ≠ l' → l ⊓ l' = ⊥) ∧
    (orb W ω y).ncard = (m + 1) * orderOf c * (lines W y).ncard
```

Differences and notes:

- This text is part (3) of Proposition B.3 with its proof.
- Reader: `line_bound` and `lines_points` together STRONGER than the text; `line_bound` alone has all of (3) for a vector with the two properties below, and that `v` has them is in `hyperplane`; `lines_points` alone WEAKER, because `b ≥ n`, the multiplicities and the bound are in `line_bound` only. For each fixed point `y ≠ 0` it says that the nonzero fixed points on the line `ℂ w y` are the `kh` points `ω^j w y`, that two different lines have only 0 in common, and that there are exactly `b k h` points.
- `line_bound` has exactly `b k h` points and the bound, for every `x` with `T(x) = l x` and `dT(x) u = l u` for all `u` orthogonal to `x`, for every `n ≥ 1` and every primitive root of unity.
- The two conditions on `x` are the description of the hyperplane in Section B.6, with `v` for `x`. `lines W x` is the set of the lines `ℂ w x`, and the point `y` is `r • x`.
- The sentences on Example 2.1 are in the next entry.
- `StrongParking.NewMultiplicity.line_points` (file `Remarks/MultiplicityBound.lean`) has the bound with the number of the points in the place of `b k h`.

## Text after Proposition B.3: Example 2.1

Printed text:

> [...] The system of the example lies in $\mathcal H_v$. The four lines $\mathbb C wv$ are those of the vectors $(\pm1,\pm1,\pm1)$, so $b = 4$, and the points $\omega^jwy$ are the $16$ points of multiplicity four. There the bound is $125 - 3 \cdot 16 = 77$, and there is equality.

Status: proved. Lean: `StrongParking.GapLines.four_lines` (file `Remarks/PointsOnLines.lean`), with `StrongParking.GapMultiplicity.s_four` (file `Remarks/HyperplanePointCount.lean`).

Formal text (`Remarks/PointsOnLines.lean`):

```lean
theorem four_lines :
    (∀ t : ℂ, t ≠ 0 → (lines W4 (t • ![1, 1, 1])).ncard = 4) ∧
    ∀ r : ℂ, 3 * r ^ 4 = 1 → ∀ ω : ℂ, IsPrimitiveRoot ω 4 →
      ![r, r, r] ∈ VT Tex ∧ (lines W4 ![r, r, r]).ncard = 4 ∧ (orb W4 ω ![r, r, r]).ncard = (lines W4 ![r, r, r]).ncard * (1 * 4) ∧
      (VT Tex).ncard + (2 ^ (3 - 1) - 1) * ((lines W4 ![r, r, r]).ncard * (1 * 4)) = (1 * 4 + 1) ^ 3
```

Formal text (`Remarks/HyperplanePointCount.lean`):

```lean
variable {n : ℕ}
variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}
theorem s_four {c : W4} (hc : IsCoxeterElt W4 c) :
    (∃ α : Basis (Fin 3) ℝ (EV 3), Sys W4 α PARKSTRONG.s ∧ ⟪α 0, α 2⟫ = 0 ∧ (∃ t : ℂ, t ≠ 0 ∧ oc α 0 = t • ![1, 1, 1]) ∧
      ∀ Υ : (Fin 3 → MvPolynomial (Fin 3) ℂ) →ₗ[ℂ] ℂ,
        (∀ T, NewHyperplane.Eqv W4 ((0 + 1) * orderOf c + 1) T → ∃ l : ℂ, (∀ i, eval (oc α 0) (T i) = l * oc α 0 i) ∧ ∀ u, oc α 0 ⬝ᵥ u = 0 → ∀ i, de (oc α 0) u (T i) = (l + Υ T) * u i) →
        Υ Tex = 0) ∧
    Choice W4 c 0 Tex ∧
    ∀ r : ℂ, 3 * r ^ 4 = 1 → ∀ ω : ℂ, IsPrimitiveRoot ω ((0 + 1) * orderOf c) →
      ![r, r, r] ∈ ComplexParking.VT Tex ∧
      NewMultiplicity.orb W4 ω ![r, r, r] = {x | x ∈ ComplexParking.VT Tex ∧ ∀ i, x i ≠ 0} ∧
      (NewMultiplicity.orb W4 ω ![r, r, r]).ncard = 16 ∧
      (∀ y ∈ NewMultiplicity.orb W4 ω ![r, r, r], PARKDEGEN.mult Tex y = 4) ∧
      (ComplexParking.VT Tex).ncard = 77 ∧
      (ComplexParking.VT Tex).ncard + (NewMultiplicity.orb W4 ω ![r, r, r]).ncard * (2 ^ (3 - 1) - 1) = ((0 + 1) * orderOf c + 1) ^ 3
```

Differences and notes:

- Reader: each theorem alone WEAKER, the two together SAME. `four_lines` has `b = 4` and the equality with `b k h = 16`. `s_four` has the hyperplane, the 16 points of multiplicity four and the 77 fixed points.
- That the four lines are those of `(±1,±1,±1)` is not a clause of its own. It follows from the two theorems: by `s_four` the points `ω^j w y` are all fixed points without a coordinate 0, and by `four_lines` they are on four lines.
- The equality is `77 + 16 · 3 = 5^3`. The first simple reflection `s 0` belongs to the end node, and its vector is a multiple of `(1,1,1)`.

## Section B.7: the numbers λ of the table, and the leading coefficients

Printed text:

> The last column of the table gives the number $\lambda$ with $T(v) = \lambda v$ at the stated vector $v$, for $T$ as printed above, before this multiplication.
>
> [The column, written as a list:] $G_{25}$: $12$; $G_{26}$: $-763$; $G_{24}$: $361 + 180\alpha$; $G_{27}$: $3907685673$.
>
> [For $G_{24}$; "in the same way" for $G_{27}$:] Let $f_2$ be the multiple of $\det H(f_1)$ with leading coefficient $1$ in the lexicographic order $x > y > z$, let $\xi_2 = H(f_1,f_1)\operatorname{grad} f_2$ and $\xi_1 = H(f_1,f_2)\operatorname{grad} f_2$, and let $f_3$ be the multiple of $(\operatorname{grad} f_2)^{\mathsf T}\xi_2$ with leading coefficient $1$.

Status: proved. Lean: `StrongParking.TextLineValues.line_values` (file `Remarks/TextLineValues.lean`), `StrongParking.TextLeadingOne.leading_one` (file `Remarks/TextLeadingOne.lean`), `StrongParking.FourRanks.rank_iff`, `StrongParking.FourRanks.four_ranks` (file `Remarks/FourRanks.lean`).

Formal text:

```lean
theorem line_values :
    (fun i => eval ![1, -1, 0] (T25 i)) = (12 : ℂ) • ![(1 : ℂ), -1, 0] ∧
    (fun i => eval ![1, 0, 0] (T26 i)) = (-763 : ℂ) • ![(1 : ℂ), 0, 0] ∧
    (fun i => eval ![1, 0, 0] (T24 i)) = (361 + 180 * al) • ![(1 : ℂ), 0, 0] ∧
    (fun i => eval ![0, 0, 1] (T27 i)) = (3907685673 : ℂ) • ![(0 : ℂ), 0, 1]
```

Formal text:

```lean
theorem leading_one :
    (∃ a : ℂ, f24_2 = C a * (hess f24).det) ∧ MonomialOrder.lex.Monic f24_2 ∧
    (∃ a : ℂ, f24_3 = C a * (grad f24_2 ⬝ᵥ xi f24 f24 f24_2)) ∧ MonomialOrder.lex.Monic f24_3 ∧
    (∃ a : ℂ, f27_2 = C a * (hess f27).det) ∧ MonomialOrder.lex.Monic f27_2 ∧
    (∃ a : ℂ, f27_3 = C a * (grad f27_2 ⬝ᵥ xi f27 f27 f27_2)) ∧ MonomialOrder.lex.Monic f27_3
```

Differences and notes:

- Reader: `line_values` FAITHFUL ON A SMALLER SCOPE than the table: it has the column `λ` only. The column with the ranks (741, 1596, 990, 4278) is in `four_ranks` (file `Remarks/FourRanks.lean`), over the complex numbers and not modulo 107; `rank_iff` is the criterion. A separate reader compared these two with the print, the four maps not included: MATCH ([`READERS.md`](READERS.md), Section 6). The reader of `line_values` computed the four numbers again from the Lean definitions in exact arithmetic, but did not compare the maps and the vectors with the print; the entry on Remark 12.8 has that comparison for the maps. The vectors in the theorem, `(1,-1,0)`, `(1,0,0)`, `(1,0,0)` and `(0,0,1)`, are those of the four printed items in the entry on Remark 12.8.
- Reader: `leading_one` FAITHFUL. The reader computed the leading coefficients again from the Lean definitions.
- `al` is `α = (-1 + √-7)/2`. The maps `T25`, `T26`, `T24`, `T27` are those of Remark 12.8, and `X 0 > X 1 > X 2` is the order `x > y > z`. `Monic` says that the leading coefficient is 1.
- In the file `Remarks/S12_7.lean` the constants of `f_2` and `f_3` are written down as numbers. `leading_one` says that they are the printed ones.
