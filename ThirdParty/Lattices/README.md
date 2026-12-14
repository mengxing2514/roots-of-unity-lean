# Lattice proof dependency

This local Lake package contains a source subset of
[Anthropic's formal-math repository](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices)
at commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, distributed under
Apache-2.0. See LICENSE and NOTICE.

The upstream Lean sources needed by the dependency are adapted to the
parent project's Lean 4.36.0 and Mathlib pin. Modules in `LrrCompat` add
the rank-sensitive Gaussian counting refinements, lattice volume and
projection interfaces, and auxiliary compatibility lemmas used in the
roots-of-unity proof. The complete dependency is checked by Lean; no
lattice estimate is postulated in the parent proof.
