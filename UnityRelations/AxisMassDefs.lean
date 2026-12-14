module

public import UnityRelations.CorrelationDefs
public import UnityRelations.HeavyRowsDefs

@[expose] public section

/-! Adjoining one prime replaces each generator by the d + 1 row
positions in the quotient by the constant vectors. -/
noncomputable section
namespace Unity.Correlation

variable {ι G : Type*} [AddCommGroup G]

def axis (a : ι → G) (d : ℕ) : Fin (d + 1) × ι → (Fin d → G) :=
  fun ij k => (if ij.1 = k.succ then a ij.2 else 0) -
    (if ij.1 = 0 then a ij.2 else 0)

def axisT (t : ι → ℝ) (d : ℕ) : Fin (d + 1) × ι → ℝ :=
  fun ij => t ij.2

end Unity.Correlation
end
