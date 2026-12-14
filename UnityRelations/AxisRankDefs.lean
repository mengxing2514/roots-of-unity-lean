module

public import UnityRelations.AxisMassDefs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

namespace Unity.Correlation

variable {ι G : Type*} [AddCommGroup G]

/-- Every nonzero integral submodule stable under the label and weight
symmetries has at least this rank. -/
def AxisRank (a : ι → G) (t : ι → ℝ) (n : ℕ) : Prop :=
  ∀ V : Submodule ℤ G, V ≠ ⊥ →
    (∀ (T : G ≃ₗ[ℤ] G) (e : Equiv.Perm ι),
      (∀ i, T (a i) = a (e i)) → (∀ i, t (e i) = t i) →
      ∀ x ∈ V, T x ∈ V) →
    n ≤ Module.finrank ℤ V

end Unity.Correlation
