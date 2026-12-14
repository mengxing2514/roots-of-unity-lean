# Counting relations and colouring the roots of unity

Wenxuan Chen · [ORCID 0009-0007-1108-7147](https://orcid.org/0009-0007-1108-7147) · [Verification runs](https://github.com/mengxing2514/roots-of-unity-lean/actions/workflows/verify.yml)

This repository contains Lean proofs of Theorems 1.1–1.6 of the revised paper. The two libraries have separate entry points. [UnityRelations](UnityRelations.lean) treats prescribed sums, growth, colouring and variable coefficients. [UniformCount](UniformCount.lean) proves the uniform factorial bound for arbitrary fixed complex coefficients. The [verification instructions](#reproduce-the-verification) include both audits and kernel replay.

## Main theorems

In a vanishing sum, minimality means that no nonempty proper subsum vanishes. We count ordered solutions of $\sum_{i=1}^k a_i z_i=0$ by fixing $z_k=1$ to remove common rotation. For a prescribed sum, the prohibition on vanishing subsums includes the entire sum.

| Theorem | Lean declaration | Conclusion |
| --- | --- | --- |
| 1.1 | [`Unity.theorem_1_1`](UnityRelations/FixedTheorem.lean) | An absolute exponential bound for multisets with a prescribed sum, and a factorial times an exponential for ordered equations over a fixed field. |
| 1.2 | [`Unity.theorem_1_2`](UnityRelations/GrowthTheorem.lean) | Two finite exponential growth rates for minimal vanishing sums, both strictly greater than $59/20$. |
| 1.3 | [`Unity.theorem_1_3`](UnityRelations/ColourTheorem.lean) | Finite colourings at every positive integer height, with the same sharp leading constant for ordinary and fractional colouring. |
| 1.4 | [`Unity.theorem_1_4`](UnityRelations/HeightTheorem.lean) | Matching bounds for variable integer coefficients, uniform in their height. The lower bound allows all roots to be distinct and the last coefficient to equal $-1$. |
| 1.5 | [`Unity.theorem_1_5`](UnityRelations/RationalTheorem.lean) | Matching bounds for variable rational coefficients, a construction of a prescribed common order and a criterion on the allowed prime factors. |
| 1.6 | [`UniformCount.fixed_complex_bound`](UniformCount.lean) | Finiteness and a uniform bound $k!C^k$ over all fixed nonzero complex coefficients, with an [explicit constant](UniformCount-audit.txt). |

### Prescribed sums and growth

For every complex target, at most $C^n$ multisets of $n$ roots of unity have that sum and no nonempty zero subsum. Repetition is allowed. For fixed nonzero coefficients in a field $E\subseteq\mathbb C$ with $E\cap\mathbb Q^{\mathrm{ab}}\subseteq\mathbb Q(\mu_c)$, where $c$ is positive and even, the ordered count is at most $n!(Cc)^n$. The same absolute constant works for all targets, fields, conductors and lengths. See [the field condition](UnityRelations/WeightedField.lean) and [the multiset definition](UnityRelations/RootColour.lean).

Write $N(k)$ for the number of [rotation classes](UnityRelations/GrowthRotation.lean) of minimal vanishing multisets of size $k$. Write $M_{\mathrm{eq}}(k)$ for the [ordered count](UnityRelations/GrowthOrdered.lean) with every coefficient equal to one. Then

$$
N(k)=\lambda^{k+o(k)},\qquad
M_{\mathrm{eq}}(k)=(k-1)!\,\lambda_{\mathrm{ord}}^{k+o(k)},\qquad
59/20<\lambda_{\mathrm{ord}}\le\lambda<\infty .
$$

The [finite construction](UnityRelations/MarkedFamily.lean) and [rational certificate](UnityRelations/RateCert.lean) also give a [direct proof of both eventual lower bounds](UnityRelations/GrowthLower.lean) independent of Theorem 1.1.

### Colouring

A colour class is $H$-independent if its distinct members support no nontrivial integer relation with coefficients in $[-H,H]$. At height one this says that different finite subsets have different sums. For a finite nonempty set $S$ let $\alpha_H(S)$ be the largest size of an independent subset. The [formal definitions](UnityRelations/Colouring13.lean) give $\chi_H^*=\sup_S |S|/\alpha_H(S)$ and the least palette size $\chi_H$. For all integers $H\ge1$,

$$
2e^\gamma\log(H+1)\le\chi_H^*\le\chi_H
\le 2e^\gamma\log(H+1)+C\log\log(3H).
$$

The [packing argument](UnityRelations/ColourLower.lean) proves the lower bound. The upper bound combines [cyclotomic lattices](UnityRelations/CyclotomicLattice.lean), [a count of possible supports](UnityRelations/RoughClosing.lean) and [a finite palette](UnityRelations/UpperPalette.lean). There is also a [short deduction at height one](UnityRelations/FixedTheorem.lean) from the prescribed sum estimate.

### Variable coefficients

The [definitions](UnityRelations/VariableDefs.lean) count an ordered tuple just once, however many choices of coefficients witness its membership. For $R_H(k)$ each coefficient is a nonzero integer of absolute value at most $H$. For all sufficiently large $k$, uniformly in $H\ge1$,

$$
\left(\frac{R_H(k)}{(k-1)!}\right)^{1/(k-1)}
\asymp \min\{\log(2H),\log\log(3k)\}.
$$

For arbitrary nonzero rational witnesses the count $R(k)$ lies between $(ck\log\log k)^k$ and $(Ck\log\log k)^k$ for all sufficiently large $k$. The lower bound holds in a single cyclic group, with distinct roots whose orders have the same squarefree least common multiple $m\asymp k\log\log k$.

Restricting the orders to prime factors in $\mathcal P$ gives $R_{\mathcal P}(k)\le k![C\rho_{\mathcal P}(\log(2k))]^k$, where $\rho_{\mathcal P}(x)$ is the product of $p/(p-1)$ over primes $p\in\mathcal P$ up to $x$. A bound $k!C_{\mathcal P}^k$ holds at every length exactly when $\sum_{p\in\mathcal P}1/p$ converges.

The proofs share a [row estimate](UnityRelations/RowSampling.lean) obtained by sampling conjugates along two directions and [interpolating in two powers](UnityRelations/DividedRows.lean). The height argument uses [two trials for partial recovery](UnityRelations/ProbeSupport.lean), [successive differences](UnityRelations/MiddleScan.lean) and [a collision estimate for the remaining rows](UnityRelations/LeafEstimate.lean).

## Fixed complex coefficients

Theorem 1.6 fixes one tuple $a=(a_1,\ldots,a_k)$ of nonzero complex coefficients. The [two final declarations](UniformCount.lean) give the following statement with an explicit constant and with an existential constant. One constant works for every $k\ge2$ and every $a$.

Writing $M(a)$ for the number of ordered nondegenerate solutions with $z_k=1$, we have

$$
M(a)\le k!\,(2^{1\,000\,000})^k.
$$

The proof includes finiteness. The roots may repeat and may have arbitrary orders. A [finite subset argument](UniformCount/RootTransfer.lean) passes from each finite cyclic group to all roots of unity. This also bounds any restriction on their orders by inclusion.

* [DenseBound](UniformCount/DenseBound.lean) supplies a dissociated set of density at least $2^{-26}$ in every finite group of roots.
* [LocalPFRMeasure](UniformCount/LocalPFRMeasure.lean) applies the entropy form of the polynomial Freiman–Ruzsa theorem. [DoubleMinor](UniformCount/DoubleMinor.lean) and [TrialParts](UniformCount/TrialParts.lean) use linear information to partition the entries of a shuffled array.
* [TrialError](UniformCount/TrialError.lean) bounds the cost of predicting the next bit of a row label. [TrialDecode](UniformCount/TrialDecode.lean) reconstructs the rows, and [TallyAssembly](UniformCount/TallyAssembly.lean) combines the estimates.

The revised paper uses a different numerical argument to obtain $k!\,2^{494k}$. Its sharper bounds, including $\lambda_{\mathrm{ord}}>3.0836$ and the lower bound $2e^\gamma$ for a single sequence of positive integer coefficients, are proved in the text. The Lean results above use $59/20$ and $2^{1\,000\,000}$.

The [first version of the repository](https://github.com/mengxing2514/roots-of-unity-lean/tree/8cb6705d9d9e767a4557b7fd6179d6ccce186583) included two conditional steps from an earlier proof using trees. They remain available in [TreeCharge](UnityRelations/TreeCharge.lean) and [RecordMass](UnityRelations/RecordMass.lean). The proof in `UniformCount` is independent of them.

## Reproduce the verification

Install [Elan](https://leanprover-community.github.io/install/) and Git. From the repository root, fetch the Mathlib cache with `lake exe cache get`. Each target can be checked separately.

### Theorems 1.1 to 1.5

```sh
lake --wfail build UnityRelations
lake env lean -j1 -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) checks every exported declaration of `UnityRelations` and prints the main statements and definitions. The [audit report](Lean-audit.txt) includes the hypotheses of the earlier tree estimates.

### Theorem 1.6

```sh
lake build UniformCount
lake env lean -j1 -DautoImplicit=false AuditUniformCount.lean
```

[AuditUniformCount.lean](AuditUniformCount.lean) prints the main statements, the proof of the explicit bound and the axiom dependencies of both results and four intermediate theorems. The [report](UniformCount-audit.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The [source checksums](verification/UniformCount/SHA256SUMS) cover 135 Lean files including three shared modules and the audit. On a checkout with LF line endings, run `sha256sum -c verification/UniformCount/SHA256SUMS` from the root.

### Kernel replay

Use a shell that preserves UTF-8 when redirecting standard output. The exports require roughly 1.5 GB of disk space in total.

```sh
lake env leanexport UnityRelations -- Unity.theorem_1_1 Unity.theorem_1_2 Unity.theorem_1_3 Unity.theorem_1_4 Unity.theorem_1_5 > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson

lake env leanexport UniformCount -- UniformCount.fixed_complex_bound_explicit > .lake/explicit.ndjson
lake env leanchecker --from-export .lake/explicit.ndjson
```

The [replay log](verification/UniformCount/replay.txt) and [export summary](verification/UniformCount/check_export_explicit.json) record checks of the standalone `UniformCount` proof before it was incorporated here. The default kernel and five further checks used the same export. Some checkers share code and count declarations differently. An export from a fresh build may use different internal numbering. To check the structure and axiom list of a new export, run the following command in addition to kernel replay.

```sh
python verification/UniformCount/check_export.py .lake/explicit.ndjson --expect UniformCount.fixed_complex_bound_explicit
```

The [workflow](.github/workflows/verify.yml) builds the two libraries and compares their audit outputs with the reports above. For a build without the project cache, select **Run workflow** and tick the clean build option.

## Dependencies and acknowledgements

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.36.0, [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [PFR](https://github.com/teorth/pfr/tree/54dc86a9c2eb28daf5b9f7593205cdc12345f27c). In particular, [`weak_PFR_int`](https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/WeakPFR.lean#L1025) supplies the dimension estimate. The proof for arbitrary coefficients uses [the improved entropy bound](https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/ImprovedPFR.lean).

The [lattice package](ThirdParty/Lattices/README.md) adapts a subset of Anthropic's formal mathematics project. The proof of Mertens' estimate uses [files from the PrimeNumberTheoremAnd project](UnityRelations/Vendor/PNT/NOTICE.md). Each directory includes its upstream licence and provenance.

OpenAI Codex assisted in developing the mathematical arguments, writing and checking the Lean proofs, and preparing this documentation.
