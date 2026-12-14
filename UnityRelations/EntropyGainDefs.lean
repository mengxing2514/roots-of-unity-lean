module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Set.Card

/-!
Finite distributions and the two geometric inputs for the entropy increment.
The affine dimension is the dimension of the lattice of differences, the
definition used by the integer version of the weak PFR theorem.
-/

@[expose] public section

noncomputable section

open scoped Pointwise
open Finset Real

namespace Unity.EntropyGain

variable {G : Type*}

/-- All sums below ignore values of the weight outside this support. -/
structure Law (S : Finset G) (p : G → ℝ) : Prop where
  pos : ∀ x ∈ S, 0 < p x
  total : ∑ x ∈ S, p x = 1

def mean (S : Finset G) (p f : G → ℝ) : ℝ := ∑ x ∈ S, p x * f x

def entropy (S : Finset G) (p : G → ℝ) : ℝ :=
  mean S p fun x => -Real.log (p x)

variable [AddCommGroup G]

/-- The integer rank of the direction module of the affine span. -/
def dimension (S : Finset G) : ℕ := Module.finrank ℤ (vectorSpan ℤ (S : Set G))

/-- The partition sum with energy function ℓ and inverse temperature r. -/
def partition (S : Finset G) (ℓ : G → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ S, Real.exp (-(r : ℝ) * ℓ x)

/-- The affine mass estimate for finite samples in every Cartesian power. -/
def AffineMass (ℓ : G → ℝ) (r : ℕ) (b : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n → G)),
    (∑ x ∈ A, Real.exp (-(r : ℝ) * ∑ i, ℓ (x i))) ≤ Real.exp (b * dimension A)

/-- The exact difference-set conclusion of teorth/pfr, WeakPFR.lean,
`weak_PFR_int`, applied to all finite powers of the lattice. -/
def GGMT (G : Type*) [AddCommGroup G] : Prop :=
  ∀ (n : ℕ) {A : Set (Fin n → G)} [Finite A], A.Nonempty → ∀ {K : ℝ},
    (Nat.card (A - A) : ℝ) ≤ K * Nat.card A →
    ∃ B : Set (Fin n → G), B ⊆ A ∧
      (Nat.card B : ℝ) ≥ K ^ (-17 : ℝ) * Nat.card A ∧
      (Module.finrank ℤ (vectorSpan ℤ B) : ℝ) ≤ (40 / Real.log 2) * Real.log K

/-- Symmetry only concerns the finite support, with no assumptions on
the mass assigned to other points. -/
def Symmetric (S : Finset G) : Prop := ∀ x ∈ S, -x ∈ S

/-- The logarithmic form of the two-copy correlation estimate. -/
structure Energy (ℓ : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ℓ x
  even : ∀ x, ℓ (-x) = ℓ x
  correlation : ∀ x y, ℓ (x-y) + ℓ (x+y) ≤ 2 * (ℓ x + ℓ y)

/-- A rate bounding masses of affine sections in all powers and optimal
already for symmetric finite sections of one copy. -/
structure Profile (ℓ : G → ℝ) (b : ℕ → ℝ) : Prop where
  nonneg : ∀ r, 1 ≤ r → 0 ≤ b r
  affine : ∀ r, 1 ≤ r → AffineMass ℓ r (b r)
  least : ∀ r, 1 ≤ r → ∀ c : ℝ, 0 ≤ c →
    (∀ S : Finset G, Symmetric S → partition S ℓ r ≤ Real.exp (c * dimension S)) → b r ≤ c

variable [DecidableEq G]

/-- Push forward the product measure by subtraction. -/
def difference (S : Finset G) (p : G → ℝ) (z : G) : ℝ :=
  ∑ a ∈ (S ×ˢ S).filter (fun a => a.1 - a.2 = z), p a.1 * p a.2

def diffEntropy (S : Finset G) (p : G → ℝ) : ℝ :=
  entropy (S - S) (difference S p)

def doubling (S : Finset G) (p : G → ℝ) : ℝ :=
  diffEntropy S p - entropy S p

/-- Absolute constants, independent of the axis list and its parameters. -/
def incrementConstant : ℝ := 2 * (17 + 40 / Real.log 2)

def gainConstant : ℝ := 1 / (2 * incrementConstant)

end Unity.EntropyGain
