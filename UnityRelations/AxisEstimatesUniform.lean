module

public import UnityRelations.AxisEstimatesLocal

/-!
# A single pair of constants for all finite signed geometric models
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model
open Unity.MomentInsertion Unity.MomentInduction Unity.MergedAxes Unity.EntropyGain
open scoped Classical

/-- The entropy threshold is fixed before choosing t. The three
upper bounds on t are uniform in the lattice and in the weights. -/
theorem uniform_of_grid
    (grid : ∀ M : Model, AddSubgroup.closure (Set.range M.a) = ⊤ → M.GridEstimate) :
    ∃ A t : ℝ, 0 ≤ A ∧ 0 < t ∧ t ≤ 1/8 ∧
      ∀ (M : Model) [Module.Free ℤ M.G] [Module.Finite ℤ M.G],
        (∑ i, M.t i) = t → AddSubgroup.closure (Set.range M.a) = ⊤ →
        (∀ B : List ℕ, GGMT (M.run B).G) → Conclusion M.moments theta A := by
  obtain ⟨D,A,hD,hA,haxes,huni⟩ := MomentInduction.uniform theta_pos theta_le_one
  obtain ⟨t₀,ht₀,huse⟩ := huni 65536
  have hd : 0 < gainFactor * D := mul_pos gainFactor_pos (zero_lt_one.trans_le hD)
  let t := min (min t₀ (1/8)) (1 / (gainFactor * D))
  have ht : 0 < t := lt_min (lt_min ht₀ (by norm_num)) (by positivity)
  have ht₁ : t ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have ht₂ : t ≤ 1/8 := (min_le_left _ _).trans (min_le_right _ _)
  have ht₃ : gainFactor * t * D ≤ 1 := by
    have h := (le_div_iff₀ hd).mp (show t ≤ 1 / (gainFactor * D) from min_le_right _ _)
    linarith only [h]
  refine ⟨A,t,by linarith only [hD,hA],ht,ht₂,?_⟩
  intro M _ _ hsum hgen gg
  exact huse t ht ht₁ M.moments M.peakValue
    (M.local_estimates_of_grid haxes ht ht₂ ht₃ hsum hgen gg (grid M hgen))

end Unity.Correlation.Model
end
