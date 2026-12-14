module

public import UnityRelations.AxisEstimatesUniform
public import UnityRelations.MomentInductionSplit

/-!
# Uniform moment estimates for the signed geometric model

The matrix inequality is obtained from the entropy gain on the actual
lattice. GGMT is the only external theorem in the statement below.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model
open Unity.MomentInduction Unity.EntropyGain
open scoped Classical

theorem grid_estimate (M : Model) (hgen : AddSubgroup.closure (Set.range M.a) = ⊤) :
    M.GridEstimate := model_split M hgen

theorem local_estimates (M : Model) [Module.Free ℤ M.G] [Module.Finite ℤ M.G]
    {D t : ℝ} (haxes : AxisEstimates theta D)
    (ht : 0 < t) (ht' : t ≤ 1/8) (hsmall : gainFactor * t * D ≤ 1)
    (hsum : (∑ i, M.t i) = t) (hgen : AddSubgroup.closure (Set.range M.a) = ⊤)
    (gg : ∀ B : List ℕ, GGMT (M.run B).G) :
    LocalEstimates M.moments M.peakValue theta t 65536 :=
  M.local_estimates_of_grid haxes ht ht' hsmall hsum hgen gg (M.grid_estimate hgen)

/-- The constants are independent of the group, the generators, the
number of labels, and all the lists arising by the allowed operations. -/
theorem uniform :
    ∃ A t : ℝ, 0 ≤ A ∧ 0 < t ∧ t ≤ 1/8 ∧
      ∀ (M : Model) [Module.Free ℤ M.G] [Module.Finite ℤ M.G],
        (∑ i, M.t i) = t → AddSubgroup.closure (Set.range M.a) = ⊤ →
        (∀ B : List ℕ, GGMT (M.run B).G) → Conclusion M.moments theta A :=
  uniform_of_grid grid_estimate

end Unity.Correlation.Model
end
