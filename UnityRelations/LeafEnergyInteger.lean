module

public import UnityRelations.LeafEnergyDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import PFR.WeakPFR

/-! The integer lattice case of the dimension theorem. -/

@[expose] public section
namespace Unity.LeafEnergy
open scoped Pointwise

theorem integer_piece {G : Type*} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
    {A : Set G} [Finite A] (h : A.Nonempty) {K : ℝ}
    (hk : (Nat.card (A - A) : ℝ) ≤ K * Nat.card A) :
    ∃ Y : Set G, Y ⊆ A ∧ K ^ (-17 : ℝ) * Nat.card A ≤ (Nat.card Y : ℝ) ∧
      (Module.finrank ℤ (Submodule.span ℤ (Y - Y)) : ℝ) ≤
        (40 / Real.log 2) * Real.log K := by
  obtain ⟨Y, hy, hm, hd⟩ := weak_PFR_int h hk
  exact ⟨Y, hy, hm, hd⟩

end Unity.LeafEnergy
