module

public import UnityRelations.LeafBookDefs

@[expose] public section
noncomputable section
namespace Unity.LeafBook
variable {α : Type}

/-- A linear readout of the old coefficients. -/
def form (U : Book α) (b : U.I → ℂ) (w : α) : ℂ :=
  ∑ i, (U.c w i : ℂ) * b i

end Unity.LeafBook
