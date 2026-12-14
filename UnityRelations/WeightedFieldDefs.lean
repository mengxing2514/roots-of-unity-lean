module

public import UnityRelations.FieldAxes
public import UnityRelations.WordDefs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite squarefree model used to pass from odd axes to arbitrary coefficient fields. -/

@[expose] public section
noncomputable section
namespace Unity.WeightedField

open Unity.FieldAxes Unity.CyclotomicSlice Unity.RootColour Unity.Words
open scoped Classical

/-- A labelled root keeps different types distinct even when their coefficients agree. -/
abbrev Word (ι : Type) := Multiset (ι × ℂ)

/-- The actual summands represented by a labelled word. -/
def values {ι : Type} (a : ι → ℂ) (s : Word ι) : Multiset ℂ :=
  s.map (fun q => a q.1 * q.2)

/-- The root component of every entry is an `m`th root. -/
def On {ι : Type} (m : ℕ) (s : Word ι) : Prop := ∀ q ∈ s, q.2 ^ m = 1

/-- Admissibility in a single fiber. There is no length restriction. -/
def Good {ι : Type} (m : ℕ) (a : ι → ℂ) (β : ℂ) (s : Word ι) : Prop :=
  On m s ∧ (values a s).sum = β ∧ Free (values a s)

/-- The weighted sum bound on every finite subset of every fiber. -/
def Bound {ι : Type} (m : ℕ) (a : ι → ℂ) (r : ℝ) : Prop :=
  ∀ (β : ℂ) (A : Finset (Word ι)), (∀ s ∈ A, Good m a β s) →
    (∑ s ∈ A, r ^ s.card) ≤ 1

/-- On every subproduct the new prime contributes only the constant relation. -/
def Fresh (D : IntermediateField ℚ ℂ) (m : ℕ) : Prop :=
  ∀ {n p : ℕ}, 0 < n → p.Prime → n * p ∣ m → ¬ p ∣ n →
    ∀ (S : Slice n p) (y : Fin p → ℂ), (∀ i, y i ∈ K D n) →
      ((∑ i, S.u i * y i) = 0 ↔ ∀ i j, y i = y j)

/-- Uniform type weights in the odd squarefree model. -/
def OddModel (C : ℕ) : Prop :=
  ∀ (D : IntermediateField ℚ ℂ) (m : ℕ), 0 < m → Odd m → Squarefree m → Fresh D m →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a : ι → ℂ), (∀ i, a i ∈ D) →
      (∀ i, a i ≠ 0) → Bound m a ((C : ℝ) * Fintype.card ι)⁻¹

end Unity.WeightedField
