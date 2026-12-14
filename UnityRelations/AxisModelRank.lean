module

public import UnityRelations.AxisModel
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model

open Unity.HeavyRows Unity.MomentInsertion
open scoped Classical

variable (M : Model)

/-- Every extra axis is a finite product of copies of the previous group. -/
theorem run_free (B : List ℕ) [Module.Free ℤ M.G] :
    Module.Free ℤ (M.run B).G := by
  induction B with
  | nil => exact (inferInstance : Module.Free ℤ M.G)
  | cons p B ih =>
    let : Module.Free ℤ (M.run B).G := ih
    change Module.Free ℤ (Fin (p - 1) → (M.run B).G)
    infer_instance

theorem run_finite (B : List ℕ) [Module.Finite ℤ M.G] :
    Module.Finite ℤ (M.run B).G := by
  induction B with
  | nil => exact (inferInstance : Module.Finite ℤ M.G)
  | cons p B ih =>
    let : Module.Finite ℤ (M.run B).G := ih
    change Module.Finite ℤ (Fin (p - 1) → (M.run B).G)
    infer_instance

end Unity.Correlation.Model
end
