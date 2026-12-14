module

public import UnityRelations.VariableDefs

@[expose] public section

namespace Unity.HeightEdges

/-- A set of distinct roots with a bounded integer representation
of one and no nonempty vanishing subsum. -/
def Block (m H d : ℕ) (S : Finset ℂ) : Prop :=
  S.card = d ∧ (∀ z ∈ S, z ^ (3*m) = 1) ∧
    ∃ b : ℂ → ℤ, (∀ z ∈ S, b z ≠ 0 ∧ (b z).natAbs ≤ H) ∧
      (∑ z ∈ S, (b z : ℂ) * z) = 1 ∧
      ∀ A ⊆ S, A.Nonempty → (∑ z ∈ A, (b z : ℂ) * z) ≠ 0

end Unity.HeightEdges
