module

public import UnityRelations.AxisModelDefs
public import UnityRelations.WeightedFieldDefs

@[expose] public section
noncomputable section

namespace Unity.WeightedField

open Unity.FieldAxes

/-- Realize the additive model at a given cyclotomic level, including every
word on that level and retaining the coefficient field as the base. -/
structure Embedding (D : IntermediateField ℚ ℂ) (n : ℕ) {ι : Type}
    (a : ι → ℂ) (M : Unity.Correlation.Model) where
  emb : M.G →+ ℂ
  inj : Function.Injective emb
  ground : ∀ x, emb x ∈ K D n
  covers : ∀ s : Word ι, On n s → ∃ x, emb x = (values a s).sum

end Unity.WeightedField
