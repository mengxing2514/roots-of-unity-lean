module

public import UnityRelations.AxisEstimatesGain

/-!
# The six local estimates for moment induction
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model
open Unity.MomentInsertion Unity.MomentInduction Unity.MergedAxes Unity.EntropyGain
open scoped Classical
variable (M : Model)

/-- The matrix estimate after the entropy gain has been supplied. -/
def GridEstimate : Prop :=
  ∀ (B : List ℕ) (q p : ℕ), Allowed (fraction theta) (p :: q :: B) → q ≤ p →
    ForAllLaws (fun x => -Real.log ((M.run B).f x)) q →
    ∃ heavy sparse grid, Split M.moments M.peakValue theta B q p heavy sparse grid

/-- The list estimates and the matrix estimate are used together only
in the last field. All other fields follow directly from the model. -/
theorem local_estimates_of_grid [Module.Free ℤ M.G] [Module.Finite ℤ M.G]
    {D t : ℝ} (haxes : AxisEstimates theta D)
    (ht : 0 < t) (ht' : t ≤ 1/8) (hsmall : gainFactor * t * D ≤ 1)
    (hsum : (∑ i, M.t i) = t) (hgen : AddSubgroup.closure (Set.range M.a) = ⊤)
    (gg : ∀ B : List ℕ, GGMT (M.run B).G) (hg : M.GridEstimate) :
    LocalEstimates M.moments M.peakValue theta t 65536 where
  mass := fun _ hB _ hp => M.run_moment_bound ht' hsum (allowed_ne_zero hB) hp
  mono := fun _ hB _ _ hr hrs => M.run_moment_mono (allowed_ne_zero hB) hr hrs
  empty := M.peakValue_empty
  holder := by
    intro B d h _
    have hd := h.axes (half_lt_fraction theta_pos) d (List.mem_cons_self ..)
    exact M.peakValue_holder (allowed_ne_zero (allowed_tail h)) (by omega)
  reorder := fun e => M.peakValue_reorder e
  split := by
    intro B q p h hq hp hq'
    have hB := allowed_tail (allowed_tail h)
    exact hg B q p h hp (M.run_gain haxes ht ht' hsmall hsum hgen hB (gg B) hq hq')

end Unity.Correlation.Model
end
