module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Rational rows with free coefficients

A witness records occurrences, so repeated roots may receive different
coefficients. The count is taken on the multiset after forgetting them.
-/

@[expose] public section

noncomputable section
namespace Unity.RowSpace
open scoped Classical

/-- An independent row has a nonzero coefficient at every point.
Linear independence already excludes zero subsums. -/
def IndependentRow (m : ℕ) (W : Submodule ℚ ℂ) (S : Finset ℂ) : Prop :=
  (∀ z ∈ S, z ^ m = 1) ∧ LinearIndependent ℚ ((↑) : ↥S → ℂ) ∧
    ∃ c : ℂ → ℚ, (∀ z ∈ S, c z ≠ 0) ∧ (∑ z ∈ S, c z • z) ∈ W

/-- A bound on arbitrary finite families of independent sets. -/
def IndependentBound (C : ℝ) (m : ℕ) (ρ : ℝ) : Prop :=
  ∀ (W : Submodule ℚ ℂ) [Module.Finite ℚ W], ∀ u : ℕ, 0 < u →
    ∀ F : Finset (Finset ℂ), (∀ S ∈ F, S.card = u ∧ IndependentRow m W S) →
      (F.card : ℝ) ≤ C ^ (Module.finrank ℚ W + u) * ρ ^ u

def total (L : Multiset (ℂ × ℚ)) : ℂ := (L.map fun p => p.2 • p.1).sum

def NoZero (L : Multiset (ℂ × ℚ)) : Prop :=
  ∀ T ≤ L, T ≠ 0 → total T ≠ 0

/-- The subspace condition on an unordered multiset. Nonvanishing of the
singletons forces the coefficient at every occurrence to be nonzero. -/
def Row (m : ℕ) (W : Submodule ℚ ℂ) (S : Multiset ℂ) : Prop :=
  (∀ z ∈ S, z ^ m = 1) ∧
    ∃ L : Multiset (ℂ × ℚ), L.map Prod.fst = S ∧ total L ∈ W ∧ NoZero L

def Bound (C : ℝ) (m : ℕ) (ρ : ℝ) : Prop :=
  ∀ (W : Submodule ℚ ℂ) [Module.Finite ℚ W], ∀ u : ℕ,
    ∀ F : Finset (Multiset ℂ), (∀ S ∈ F, S.card = u ∧ Row m W S) →
      (F.card : ℝ) ≤ C ^ (Module.finrank ℚ W + u) * ρ ^ u

end Unity.RowSpace
end
