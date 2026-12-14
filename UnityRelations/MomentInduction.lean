module

public import UnityRelations.MomentInductionCut
public import UnityRelations.MergedAxes

@[expose] public section

/-!
# Choice of constants in the moment bound

First fix the entropy gain θ. The two list estimates then have one
common constant D. The entropy threshold and its restriction on t can
be chosen after D, before applying the induction.
-/

namespace Unity.MomentInduction
open Unity.MomentInsertion Unity.MergedAxes

/-- Both list estimates used in the entropy argument. -/
def AxisEstimates (θ D : ℝ) : Prop :=
  ∀ B : List ℕ, Allowed (fraction θ) B → ∀ q : ℕ, peak B ≤ q →
    Real.log (B.prod : ℝ) ≤ D * q ∧
    (B.prod : ℝ) / ((B.map (fun b : ℕ => b - 1)).prod : ℝ) ≤ D * Real.log (2*q)

/-- The constants work for all allowed histories and all positive t
below the displayed upper bound. -/
theorem uniform {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ D A : ℝ, 1 ≤ D ∧ 1000*(D+1) ≤ A ∧ AxisEstimates θ D ∧
      ∀ qStar : ℕ, ∃ t₀ : ℝ, 0 < t₀ ∧
        ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ (M : Moments) (V : List ℕ → ℝ),
          LocalEstimates M V θ t qStar → Conclusion M θ A := by
  obtain ⟨D,A,hD,hA,hb⟩ := MergedAxes.estimates (half_lt_fraction hθ) (fraction_lt_one hθ')
  have hlist : ListBounds θ D A := by
    intro B hB q hq
    obtain ⟨hs,_,he⟩ := hb B hB q hq
    exact ⟨hs,he⟩
  refine ⟨D,A,hD,hA,?_,?_⟩
  · intro B hB q hq
    obtain ⟨hs,hr,_⟩ := hb B hB q hq
    exact ⟨hs,hr⟩
  · intro qStar
    refine ⟨timeBound θ D A qStar,timeBound_pos ..,?_⟩
    intro t ht ht' M V hl
    exact of_local_estimates hθ hθ' hD hA ht ht' hlist hl

end Unity.MomentInduction
