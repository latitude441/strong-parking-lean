# Reader reports: Theorems 1.1 to 1.7, 15 later theorems and Corollary 12.10 against their formal statements

Sections 1 to 5 are on Theorems 1.1 to 1.7, Section 6 is on the theorems that are new or have a new form in `strong-parking-v1.5` and `strong-parking-v1.6`, and Section 7 is on the second form of Corollary 12.10, which is new in `strong-parking-v1.8`.

On 29 December 2026 two AI readers of two different model families compared the seven theorems of the introduction with formal statements. Reader 1 is an OpenAI model, run through Codex. Reader 2 is a Claude model (Anthropic). This file has the reports. No person took part in the comparison, and no person has signed it.

## 1. How the comparison was made

- Each reader got the same 19 items. An item has the printed theorem, a formal statement, and the definitions that the statement uses. The formal statement and the definitions were those that Lean prints from the compiled files of `strong-parking-v1.4` and, for Theorems 1.6 and 1.7, from two propositions that are new in `strong-parking-v1.5`.
- The names of our definitions were replaced by D1, D2, and so on. The readers did not see the names, the comments, the proofs, or the other files of this repository.
- Seven items are the original statements. Seven items are the same statements with additional brackets, which change nothing. Five items have an error that a script put in. The readers knew that some items were altered, and not which ones.
- The answer to each item is MATCH or MISMATCH with a reason. The reports are used only if a reader finds at least 90 % of the planted errors and accepts at least 90 % of the unchanged statements with additional brackets, counted over the statements that the reader accepted in the original form.

Which formal statement was read:

| Theorem | Formal statement |
|---|---|
| 1.1 | `StrongParking.intro_main` |
| 1.2 | `Theorem_1_2` and `Theorem_1_2_D` of `Challenge.lean`, joined by "and" |
| 1.3 | `StrongParking.intro_duality` |
| 1.4 | `StrongParking.intro_roots` |
| 1.5 | `StrongParking.intro_sieving` |
| 1.6 | `Theorem_1_6` of `Challenge.lean` |
| 1.7 | `Theorem_1_7` of `Challenge.lean` |

For Theorems 1.1, 1.3, 1.4 and 1.5 the readers saw the theorems of `Statements.lean`, with the definitions of `Library/`. `Solution.lean` derives the propositions of `Challenge.lean` from them. `Theorem_1_6` and `Theorem_1_7` have in `Challenge.lean` the same text, with all their definitions, as the propositions that the readers saw; only the file and the namespace changed.

## 2. Verdicts

| Theorem | Reader 1 | Reader 2 |
|---|---|---|
| 1.1 | MISMATCH: "The formal statement adds the separate conclusion refLen W c = n, asserting reflection length n for c." | MATCH |
| 1.2 | MATCH | MATCH |
| 1.3 | MATCH | MATCH |
| 1.4 | MISMATCH: "The real-W gloss in (3) is quantified over all integers u outside the printed coprimality hypothesis on u." | MATCH |
| 1.5 | MISMATCH: "The formal Cat definition additionally asserts existence of a polynomial with nonnegative integer coefficients. The printed product gives no coefficient condition." | MATCH |
| 1.6 | MATCH | MATCH |
| 1.7 | MATCH | MATCH |

Both readers gave the item with additional brackets the verdict MATCH for each theorem, with one exception: Reader 1 gave MISMATCH for Theorem 1.4 in both forms, with the same reason. So Reader 1 gave two different verdicts on the two forms of Theorem 1.1, and also on those of Theorem 1.5.

Two readers agree on Theorems 1.2, 1.3, 1.6 and 1.7. They do not agree on Theorems 1.1, 1.4 and 1.5.

**The three places where Reader 1 found a difference.** In each of them the formal statement says more than the print, and it has every printed clause. Reader 2 noted the additional clause for Theorem 1.1 and gave MATCH, because it weakens nothing.

- **Theorem 1.1.** Lean also states that the reflection length of $c$ is $n$. The paper prints this in Theorem 1.3.
- **Theorem 1.4.** The print has the sentence on real groups in statement (3) for an integer $u$ prime to $kh$. Lean states it for every integer $u$.
- **Theorem 1.5.** The print defines $\mathrm{Cat}^{(k)}(q)$ as a quotient of products. Lean also states that it is a polynomial with coefficients in the natural numbers, and that only one such polynomial satisfies the equation without denominators.

## 3. The planted errors

Each reader found all five.

| Theorem | Planted error | Reader 1 | Reader 2 |
|---|---|---|---|
| 1.1 | in (1), "every map is a reduced system" in place of "there is a reduced system" | "Part (1) asserts that every polynomial tuple T is a reduced system of degree kh+1 (∀ T) instead of asserting existence (∃ T)." | "(1) says that EVERY T is a reduced system of degree kh+1, where the text says that there is one" |
| 1.2 | in the last sentence, a degree $kh+2$ in place of $kh+1$ | "Theorem 1.3 extension of (1) asserts nonemptiness of reducedSystems at kh+2, while the printed degree is kh+1." | "non-emptiness for the groups of Theorem 1.3 is stated in degree kh+2, not kh+1" |
| 1.2 | in (2), "for all maps" in place of "there is a map" | "In the real case of (2), the formal quantifier is ∀ Φ where the printed statement requires ∃ Φ." | "(2), real case: the surjection is quantified 'for all Phi' where the text says 'there is' a map" |
| 1.2 | in (3), $n \ne 1$ in place of $n = 1$ | "In (3) the criterion for every system to be reduced starts with n ≠ 1 instead of n = 1. The bijection criterion retains n = 1." | "(3), second equivalence: first case is n ≠ 1 where the text says n = 1" |
| 1.7 | in the last sentence, the elements that do not fix $v$ in place of those that fix it | "The fibre isomorphism requires closure and equivariance for x with x·v ≠ v instead of x·v = v in G_v." | "the equivariance of the fibre bijection is required for the x that do NOT fix v (mulVec v ≠ v), not for the stabilizer G_v" |

## 4. The clause tables of Reader 2

These are the tables of Reader 2 for the seven original statements. We put the names of our definitions back in the place of D1, D2, and so on; nothing else is changed. In them `Z`, `C` and `R` can stand for ℤ, ℂ and ℝ, and `exp`, `omega`, `pi` for the usual symbols. "The packet" is the text that the reader got. Reader 1 gave the reasons in Section 2 and no such tables.

### Theorem 1.1: MATCH

| Printed clause | Formal part | Result |
|---|---|---|
| W finite irreducible real reflection group of rank n | IsFinIrrRefl W on EuclideanSpace R (Fin n) | same |
| c a Coxeter element, k >= 1, omega = exp(2 pi i/(kh)) | IsCoxeterElt W c, k = m+1, omR c m with h = orderOf c | same |
| (not printed here) | refLen W c = n | additional true conclusion; weakens nothing |
| (1) there is a reduced system of degree kh+1 | there exists T with IsSys W ((m+1)*orderOf c+1) T and Reduced T | same |
| (2) for every reduced system a bijection V^T -> Park_c(k), W-equivariant, omega goes to g | for all T, IsSys -> Reduced -> IsoR c m T | same |
| (3) w g^j fixes (kh+1)^m elements, m the multiplicity of omega^j | ncard = ((m+1)*orderOf c+1)^rootMultiplicity (omega^j) (charpoly of w), all w, all integers j | same |
| (3) omega^j and omega^(-j) have the same multiplicity | last clause, all w, all integers j | same |

### Theorem 1.2: MATCH

| Printed clause | Formal part | Result |
|---|---|---|
| W, c, k, omega as in Theorem 1.1 | IsRealReflectionGroup W (finite, generated by its reflections, V nontrivial, irreducible), IsCoxeterElement W c (product of a simple system in some order), k = m + 1, omega = omega c m = exp(2 pi i/(k h)), h = orderOf c | same |
| (1) reduced systems are Zariski open in the space of homogeneous equivariant maps of degree kh+1 | ZariskiOpen {T : realMaps W (kh+1) \| IsRealSystem and Reduced}; ZariskiOpen = union of non-vanishing sets of polynomial functions | same |
| (1) the set is non-empty | {T \| ...}.Nonempty in degree (m+1)*orderOf c+1 | same |
| (2) for every system T there is a surjective map Park_c(k) -> V^T | for all T with IsRealSystem, there exists Phi with MapsTo and SurjOn from realPark W c (m+1) to Fixed T | same |
| (2) commutes with W, carries g to multiplication by omega | Phi(leftAct w a) = realMat W w . Phi a; Phi(rot c a) = omega c m . Phi a | same |
| (2) number of elements over a point is its multiplicity | ncard of the fibre over v = mult T v (complex dimension of the local ring of C[x]/(T_i - x_i) at v) | same |
| (3) every system has an equivariant bijection iff n=1, or n=2 and k=1, or n=2, k=2, h odd | (for all T, IsRealSystem -> HasRealBijection c m T) iff n = 1 or (n = 2 and m+1 = 1) or (n = 2 and m+1 = 2 and Odd (orderOf c)) | same |
| (3) every system is reduced in the same cases and in no other | (for all T, IsRealSystem -> Reduced T) iff the same three cases | same |
| (1) holds for all W of Theorem 1.3 | SatisfiesD W d ds h; ZariskiOpen (reducedSystems W (kh+1)) and (reducedSystems W (kh+1)).Nonempty | same |
| (2) holds for all W, c, omega of Theorem 1.3 | IsPrimitiveRoot omega (kh), HasEigenvalue c (omega^(-k)), for all T with IsSystem there exists Phi onto Fixed T, W- and g-equivariant, fibre count mult T v | same |

### Theorem 1.3: MATCH

| Printed clause | Formal part | Result |
|---|---|---|
| W satisfies (D) | DualData W d ds h: finite irreducible nontrivial reflection group, degrees d, codegrees ds, d i + ds i = h | same |
| k >= 1, omega primitive of order kh | k = m + 1, IsPrimitiveRoot omega ((m+1)*h) | same |
| such elements exist for every omega | exists c with IsEig c (omega^(-(m+1))) | same |
| they are conjugate | for all c, c' with the eigenvalue, IsConj c c' | same |
| l(c) = n | rlen c = n | same |
| (1) a reduced system of degree kh+1 exists | exists T in RedSys W ((m+1)*h+1) | same |
| (2) for every reduced system an equivariant bijection V^T -> Park_c(k) | for all T in RedSys, Iso c m omega T (BijOn, W-equivariant, omega goes to g) | same |
| (3) w g^j fixes (kh+1)^m elements, m the multiplicity of omega^(-j) | ncard of fixed points = ((m+1)*h+1)^rootMultiplicity (omega^(-j)) (charpoly of w), all w, all integers j | same |
| n! h^n/\|W\| factorizations into n reflections | ncard {t : Fin n -> W \| all reflections, product c} = n! * h^n / card W | same |
| the braid group on n strands permutes them transitively | any two such factorizations are related by BraidEq, the equivalence closure of (a,b) -> (a b a^-1, a) | same |

### Theorem 1.4: MATCH

| Printed clause | Formal part | Result |
|---|---|---|
| W satisfies (D) | DualData W d ds h | same |
| c has the eigenvalue zeta^-1, zeta = exp(2 pi i/h) | IsEig c (exp(2 pi i/h))^-1 | same |
| k >= 1, u prime to kh, omega = exp(2 pi i u/(kh)) | k = m+1, u an integer with IsCoprime u ((m+1)*h), exp(2 pi i u/((m+1)*h)) | same |
| the four statements are equivalent | List.TFAE of the four entries below | same |
| (1) every reduced system has an equivariant bijection carrying omega to g | for all T in RedSys W ((m+1)*h+1), Iso c m omega T | same |
| (2) c and c^u are conjugate | IsConj c (c^u) | same |
| (3) u = d*_i + 1 modulo h for some i | exists i, u = ds i + 1 [ZMOD h] | same |
| (3) for real W: u is congruent to an exponent | IsRealGroup W (conjugate to real matrices) -> (exists i, u = ds i + 1) iff (exists i, u = d i - 1) modulo h | same |
| (4) Q_W in Q(zeta), and zeta -> zeta^u fixes Q_W | FixesQW W h u: QW W <= Kz h, and each automorphism sending zeta to zeta^u fixes the elements of QW W (the field of traces) | same |
| [Q_W : Q] = phi(h) / number of d_i - 1 prime to h | finrank Q (QW W) = totient h / card {i \| (d i - 1).Coprime h} | same |

### Theorem 1.5: MATCH

| Printed clause | Formal part | Result |
|---|---|---|
| W satisfies (D), k >= 1 | DualData W d ds h, k = m + 1 | same |
| c as in Theorem 1.4 | IsEig c (exp(2 pi i/h))^-1 | same |
| NC^(k): tuples with product c and lengths adding to n | NC c (m+1) | same |
| Cat^(k)(q) = product of (1-q^(kh+d_i))/(1-q^(d_i)) | the unique P in N[q] with P * prod(1-X^(d i)) = prod(1-X^(kh+d i)) (IsCat) | same; polynomial form with its uniqueness |
| (1) \|NC^(k)\| = Cat^(k)(1) | ncard (NC c (m+1)) = P(1) | same |
| (2) the map (v_0,...,v_k) -> (b v_0 b^-1, b, v_1, ..., v_{k-1}), b = c v_k c^-1 | rotT c | same |
| (2) its j-th power fixes Cat^(k)(omega^j) elements, omega = exp(2 pi i/(kh)) | for all integers j, ncard = P(exp(2 pi i/((m+1)*h))^j) | same |
| (3) the map (v_0,...,v_k) -> (b, v_0, ..., v_{k-1}) | rotH c | same |
| (3) its j-th power fixes Cat^(k)(eta^j) elements, eta = exp(2 pi i/((k+1)h)) | for all integers j, ncard = P(exp(2 pi i/((m+1+1)*h))^j) | same |

### Theorem 1.6: MATCH

| Printed clause | Formal part | Result |
|---|---|---|
| W satisfies (D) | SatisfiesD W d ds h, invariants f of degrees d (IsBasicInvariants), d monotone, h = d last | same |
| c and v as above | c v = exp(-2 pi i/h) v and quotientMap f v = lastVector last (f(v) is the last unit vector). The earlier text is not in the packet | same, as far as the packet shows |
| Z finite and not empty | Z : Finset C, Z.Nonempty | same |
| Pi_Z | deck group of p : Y -> C minus Z with IsUniversalCovering p (Y simply connected, p a covering map) | same |
| delta_infinity, delta_z | IsLargeCircle: deck map w -> w + 2 pi i on the lift j of exp near infinity; IsSmallCircle: positive loop around z alone, for each z in Z | same |
| s in C^n with all roots in Z | pointsWithRootsIn W f last Z: each t with s + t e_last in the discriminant lies in Z | same |
| the map s -> rho_s | P, fixed by the unique lift x (IsNormalizedLift: f(x(y)) = s + p(y) e_last, asymptotic to exp(w/h) v) and x(delta y) = rho(delta) x(y) (HasMonodromy) | same |
| bijection onto the homomorphisms with rho(delta_infinity) = c^-1 and rank sum n | BijOn P (pointsWithRootsIn ...) {rho \| rho dinf = c^-1 and sum over Z of rank(1 - rho(delta z)) = n} | same |

### Theorem 1.7: MATCH

| Printed clause | Formal part | Result |
|---|---|---|
| standing data W, k, omega, c | SatisfiesD W d ds h, k = m+1, IsPrimitiveRoot omega (kh), HasEigenvalue c (omega^(-k)) | same |
| T is a system of degree kh+1 | IsSystem W ((m+1)*h+1) T | same |
| Phi is a map constructed in the proof of Theorem 8.8 | IsConstructed c m h omega T Phi: a reduced T_1, a > 0, T_t = (1-t)T + t T_1 reduced on (0,a], continuous fixed-point paths, an equivariant bijection F, Phi(F y) = limit of the path at 0. Theorem 8.8 is not printed in the packet; read against the names T_1, a, V^{T_a} in the sentence | same, as far as the packet shows |
| v in V^T | v in Fixed T | same |
| H is a subgroup of the stabilizer G_v in W x C_kh | H : Subgroup (W x ZMod(kh)), hv : v in fixedSpace omega H (all of H fixes v) | same |
| exactly mult_{V^H}(v) elements of the fibre are fixed by H | for each linear chart e of V^H the restriction S of T exists, and for each such S, ncard {a in fibre \| H fixes a} = mult S (e^-1 v) | same |
| the G_v-set does not depend on T_1, a or the isomorphism | for all Phi' with IsConstructed there is a bijection beta of the fibres over v | same |
| the isomorphism is one of G_v-sets | for all x with actV omega x . v = v: x keeps the fibre and beta(x a) = x beta(a) | same |

## 5. What this comparison does not show

- It is a comparison by AI systems. For the main theorems, please compare Section 1 of [`VERIFY.md`](../VERIFY.md) with the paper yourself.
- The readers saw one theorem at a time. Where a theorem refers to earlier text, for example to the map $\Phi$ in Theorem 1.7 or to $c$ and $v$ in Theorem 1.6, the readers did not have that text, and Reader 2 says so in its tables.
- **Theorem 1.6 uses another group than the print of the introduction.** The introduction takes for $\Pi_Z$ the fundamental group of $\mathbb C \setminus Z$ with the base point far out. The formal statement takes the group of the deck transformations of a universal covering with a fixed component far out, as Section 6.2 of the paper does. Section 6.2 describes the covering also by classes of paths from a base point. Both readers saw the group of deck transformations and gave MATCH. The theorem `StrongParking.DeckGroup.deck_fundamental` proves that the two groups are the same, with the same elements $\delta_\infty$ and $\delta_z$, and `StrongParking.DeckGroup.reconstruction_fundamental` is Theorem 1.6 with the fundamental group. These two readers did not see these two theorems; the reader of Section 6 did.
- `Theorem_1_6_objects` and `Theorem_1_7_objects`, which state that the objects of the two theorems exist, were not among the items of this comparison. They are in Section 6.
- The other statements of the paper were not among the items. [`CORRESPONDENCE.md`](CORRESPONDENCE.md) says for each of them which comparison was made.
- We have no formal statement of these theorems by a separate writer who did not see ours, and no person outside the project has repeated the comparison.

## 6. Fifteen later theorems and one definition

On 29 December 2026 one more AI reader, a Claude model (Anthropic), compared the theorems that are new or have a new form in `strong-parking-v1.5` and `strong-parking-v1.6` with the text of the paper, or with a description in words where the paper prints no statement. It is one reader, and it is of the same model family as systems that wrote formal statements of this project. No person took part.

**How it was made.** The reader got 55 items in six files. As in Section 1, an item has the text, a formal statement and the definitions that it uses, as Lean prints them, and the names of our definitions were replaced. The task was to read these files only, without the proofs, the comments, this repository, or the list of the changes. For the 16 statements of the table below, 16 items are the original statements, 12 are the same statements in other words (for example, an equation with its sides exchanged), and 27 have an error that we put in. The reader knew that some items were altered and some reworded, and not which ones. The reading counts only if the reader rejects at least 90 % of the altered items and accepts at least 90 % of the reworded items; these limits were fixed before the reading.

| Kind | Items | Right answer | Share |
|---|---|---|---|
| altered | 27 | 26 rejected | 96 % |
| reworded | 12 | 12 accepted | 100 % |
| original | 16 | 16 accepted | 100 % |

So the reading counts.

**The one altered item that the reader accepted.** In `orbit_frobenius` we removed the clause that $\partial/\partial s_n$ is the unit field. The reader gave MATCH and wrote that the clause is missing, and that it follows from two other clauses: the change to flat coordinates carries $\partial/\partial s_n$ to the last coordinate field, and this field is the unit there. We agree that it follows, so this change did not make the statement weaker. We count the item as not found all the same.

**Result for each statement.** The last column has what the reader noted at the original statement.

| Statement | Text | Verdict | Reworded items, all accepted | Altered items rejected | Note of the reader |
|---|---|---|---|---|---|
| `StrongParking.Remarks.rank_two_list` | list after Proposition 12.6 | MATCH | 1 | 2 of 2 | the added sentence that for $k = 1$ every system is reduced in rank two is stated for the listed groups only, and not for each group |
| `StrongParking.Remarks.table` | list after Proposition 12.6 | MATCH | 1 | 2 of 2 | none |
| `StrongParking.Remarks.rank_two_orders` | not printed; the orders of the 12 groups | MATCH | 0 | 1 of 1 | none |
| `StrongParking.Frobenius.orbit_frobenius` | Section 5.3 | MATCH | 1 | 1 of 2 | more than the print: a potential; the flat coordinates are a polynomial automorphism |
| `StrongParking.Frobenius.theta_frobenius` | Section 5.3 | MATCH | 0 | 2 of 2 | more than the print: a potential; the flat coordinates are a polynomial automorphism; $k = 0$ is included |
| `StrongParking.Frobenius.real_frobenius` | Section 5.3 | MATCH | 1 | 1 of 1 | $k = 0$ is included; that the flat coordinates carry the Euler field to the Euler field has no clause of its own |
| `IsFrobenius` | definition from the literature, not printed | MATCH | 1 | 2 of 2 | none |
| `StrongParking.DeckGroup.reconstruction_fundamental` | Theorem 1.6, with the fundamental group | MATCH | 1 | 2 of 2 | more than the print: $Z$ can be empty |
| `StrongParking.DeckGroup.deck_fundamental` | Section 6.2 | MATCH | 1 | 2 of 2 | more than the print: there is only one such isomorphism. The first printed sentence is read as the description of the covering and has no clause of its own |
| `StrongParking.DeckGroup.objects_exist` | not printed; the objects of the two theorems before exist | MATCH | 0 | 1 of 1 | more than the text: $Z$ can be empty, and $z$ can be outside $Z$ |
| `StrongParking.Solomon.solomon_formula` | not printed; the formula that Remark 11.6 cites | MATCH | 1 | 1 of 1 | none |
| `StrongParking.Solomon.remark_11_6_top` | Remark 11.6, last sentence | MATCH | 1 | 2 of 2 | more than the print: the coefficients are natural numbers |
| `StrongParking.FourRanks.rank_iff` | Section B.7 | MATCH | 1 | 1 of 1 | more than the print: the converse |
| `StrongParking.FourRanks.four_ranks` | Section B.7, table | MATCH | 0 | 2 of 2 | none |
| `StrongParking.Solution.theorem_1_6_objects` | not printed; the objects of Theorem 1.6 exist | MATCH | 1 | 2 of 2 | none |
| `StrongParking.Solution.theorem_1_7_objects` | not printed; the objects of Theorem 1.7 exist | MATCH | 1 | 2 of 2 | none |

**What the reader was not asked.**

- Some texts are not in the paper: we wrote them for the items on the existence of objects, on the orders of the 12 groups, on the formula of Solomon and on the definition of a Frobenius structure. In other items we added explanations in square brackets. There the verdict compares Lean with our words.
- That `GST i` is the group with the number $i$ in the list of Shephard and Todd.
- That the Frobenius structure is the one of Dubrovin, or the only one with these data.
- That the four maps `T_G24` to `T_G27` are the printed ones, and that the ranks are the same modulo 107.
- For Remark 11.6, the subgroups $K \ne W$.
- That the base point of the print is on the positive real axis. The formal base point is any point far out.

## 7. Corollary 12.10 for four explicit matrix groups

On 31 December 2026 an AI reader, a Claude model (Anthropic), compared the four cases of the second form of Corollary 12.10 with the printed corollary. It is one reader, and it is of the same model family as systems that wrote formal statements of this project. No person took part.

**How it was made.** The reader got four items, one for each group. An item has the formal statement with all definitions of the project that it uses, and, in a second file, the printed corollary with the definitions of the paper in words. The reader first wrote down what the formal statement says, and only then opened the second file. It did not see the proofs or the comments. The Lean names were not replaced, so the reader saw them. The items had no planted errors. So this reading, unlike those of Sections 1 and 6, has no test of the reader.

| Statement | Group | Degree of the system | Verdict |
|---|---|---|---|
| `StrongParking.G29Corollary.corollary` | `W29`, for $G_{29}$ | 21 | SAME |
| `StrongParking.GramCorollary.corollary32` | `grp (M32 ω)`, for $G_{32}$ | 31 | SAME |
| `StrongParking.GramCorollary.corollary33` | `grp (M33 ω)`, for $G_{33}$ | 19 | SAME |
| `StrongParking.GramCorollary.corollary34` | `grp (M34 ω)`, for $G_{34}$ | 43 | SAME |

**Differences that the reader noted.** None of them changes a verdict.

- The paper gives a name. Lean gives the group that explicit matrices generate, and never says $G_{29}$, $G_{32}$, $G_{33}$ or $G_{34}$. The step from the matrices to the name is outside of Lean. It uses the rank, the degrees and the list of Shephard and Todd.
- The theorems `G29Matrix.main`, `duality32`, `duality33` and `duality34`, which were in the items, prove (D) and the degrees for the matrix groups. The paper takes them from the classification and from Table VII of Shephard and Todd.
- For a reflection $r$ Lean asks only that $1 - r$ has rank 1. The paper also asks for finite order. For the elements of a finite group the two agree.
- In (D) Lean asks for some common order of the degrees and the codegrees with $d_i + d^*_i = h$. The paper fixes the order. The two agree.
- For $G_{32}$, $G_{33}$ and $G_{34}$ Lean covers both primitive third roots of unity. The paper prints no generators.

**What the reader was not asked.** The statements of the other new modules in `Remarks/`, which are steps of the proof, had no separate reader.
