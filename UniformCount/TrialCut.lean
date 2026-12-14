import UniformCount.TrialCutMixed
import UniformCount.TrialCutPosterior
import UniformCount.TrialPartsLevel
import UniformCount.PartEntropyCut
import UniformCount.EntropyLevelsBounds

/-! Expected cut and mixed block counts in the finite trial. -/

namespace UniformCount.Trial
noncomputable section
open Finset
open scoped Classical

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G] [Mul G]
  (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ)

/-- The direct bound before estimating the terms by the entropy budget. -/
theorem cutCount_le_partition :
    cutCount R a z j ≤ partitionCount R a z j - newEnt R (Word j) a z +
      2 * partitionResEnt R a z j + levelInfo R a z j := by
  rw [← mean_cut_eq_cutCount, partitionCount, newEnt_eq_mean, partitionResEnt_eq_mean,
    levelInfo, ← mean_sub, ← mean_const_mul, ← mean_add, ← mean_add]
  exact mean_mono fun w _ => posterior_cut_bound a z j w (partition a z w)

theorem cutCount_le_levelK :
    cutCount R a z j ≤ 481 * levelK R a z j := by
  have hres := partitionResEnt_le_levelK_160 R a z j
  have hcard := partitionCount_abs_res_le_levelK R a z j
  have habs := le_abs_self (partitionCount R a z j - newEnt R (Word j) a z)
  linarith only [cutCount_le_partition R a z j, levelInfo_le_levelK R a z j, hres, hcard, habs]

theorem mixedCount_le_levelK :
    mixedCount R a z j ≤ 962 * levelK R a z j := by
  linarith only [mixedCount_le_twice_cutCount R a z j, cutCount_le_levelK R a z j]

/-- The two rounded constants used in the level budget. -/
theorem cutCount_le_levelK_541 :
    cutCount R a z j ≤ 541 * levelK R a z j := by
  linarith only [cutCount_le_levelK R a z j, levelK_nonneg_of_partition R a z j]

theorem mixedCount_le_levelK_1082 :
    mixedCount R a z j ≤ 1082 * levelK R a z j := by
  linarith only [mixedCount_le_levelK R a z j, levelK_nonneg_of_partition R a z j]

end
end UniformCount.Trial
