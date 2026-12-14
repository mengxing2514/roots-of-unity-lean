# Counting relations and colouring the roots of unity

Wenxuan Chen · [ORCID 0009-0007-1108-7147](https://orcid.org/0009-0007-1108-7147) · [Verification runs](https://github.com/mengxing2514/roots-of-unity-lean/actions/workflows/verify.yml)

This repository contains Lean proofs of **Theorems 1.1–1.5** of the paper and two parts of the argument for **Theorem 1.6**. Start with [UnityRelations.lean](UnityRelations.lean). The [audit report](Lean-audit.txt) gives the types of the five main results, the definitions used to state them and the hypotheses in the partial results.

## Main theorems

In a vanishing sum, minimality means that no nonempty proper subsum vanishes. We count ordered solutions of $\sum_{i=1}^k a_i z_i=0$ by fixing $z_k=1$ to remove common rotation. For a prescribed sum, the prohibition on vanishing subsums includes the entire sum.

| Theorem | Lean declaration | Conclusion |
| --- | --- | --- |
| 1.1 | [`Unity.theorem_1_1`](UnityRelations/FixedTheorem.lean) | An absolute exponential bound for multisets with a prescribed sum, and a factorial times an exponential for ordered equations over a fixed field. |
| 1.2 | [`Unity.theorem_1_2`](UnityRelations/GrowthTheorem.lean) | Two finite exponential growth rates for minimal vanishing sums, both strictly greater than $59/20$. |
| 1.3 | [`Unity.theorem_1_3`](UnityRelations/ColourTheorem.lean) | Finite colourings at every positive integer height, with the same sharp leading constant for ordinary and fractional colouring. |
| 1.4 | [`Unity.theorem_1_4`](UnityRelations/HeightTheorem.lean) | Matching bounds for variable integer coefficients, uniform in their height. The lower bound allows all roots to be distinct and the last coefficient to equal $-1$. |
| 1.5 | [`Unity.theorem_1_5`](UnityRelations/RationalTheorem.lean) | Matching bounds for variable rational coefficients, a construction of a prescribed common order and a criterion on the allowed prime factors. |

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

## Scope of Theorem 1.6

Here one complex coefficient vector is fixed for all solutions being counted. The full bound is proved in the paper. The Lean development treats two steps.

* [`Unity.TreeCharge.Record.penalty_le`](UnityRelations/TreeCharge.lean) bounds the accumulated logarithmic loss for a valid tree given local estimates and a lower bound for the product of its weights.
* [`Unity.RecordMass.balance` and `Unity.RecordMass.solution_count`](UnityRelations/RecordMass.lean) derive balance from a reciprocal fixed point and bound a finite family of solutions given the local rotation estimate and disjoint record sets of sufficient mass.

The Fourier estimates, the construction of the trees, existence of the common fixed point and verification of these inputs for the actual solutions are supplied in the paper. The [audit](Audit.lean) prints the conditional statements explicitly.

## Reproduce the verification

Install [Elan](https://leanprover-community.github.io/install/) and Git. Run the following commands at the root of a clean checkout.

```sh
lake exe cache get
lake --wfail build UnityRelations
lake env lean -j1 -DwarningAsError=true Audit.lean
```

The [workflow](.github/workflows/verify.yml) skips changes confined to Markdown files and limits the Mathlib download to the modules used by the project and its dependencies. It restores compiled proofs for the same toolchain and dependency versions when available. Lake then checks the build traces and rebuilds affected modules. To verify from source without the project cache, select **Run workflow** and tick the clean build option.

The workflow checks the number of loaded project modules against the tracked sources and compares the types and axiom report with [Lean-audit.txt](Lean-audit.txt). The audit checks the transitive dependencies of every exported declaration in the project, including definitions and generated declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

For a separate kernel check, export the five proofs and their dependencies and replay them in an empty environment. The export needs about 1 GB of disk space. Use a shell that preserves UTF-8 when redirecting standard output.

```sh
lake env leanexport UnityRelations -- Unity.theorem_1_1 Unity.theorem_1_2 Unity.theorem_1_3 Unity.theorem_1_4 Unity.theorem_1_5 > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
```

## Dependencies and acknowledgements

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.36.0, [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [PFR](https://github.com/teorth/pfr/tree/54dc86a9c2eb28daf5b9f7593205cdc12345f27c). In particular, [`weak_PFR_int`](https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/WeakPFR.lean#L1025) supplies the dimension estimate.

The [lattice package](ThirdParty/Lattices/README.md) adapts a subset of Anthropic's formal mathematics project. The proof of Mertens' estimate uses [files from the PrimeNumberTheoremAnd project](UnityRelations/Vendor/PNT/NOTICE.md). Each directory includes its upstream licence and provenance.

OpenAI Codex assisted in developing the mathematical arguments, writing and checking the Lean proofs, and preparing this documentation.
