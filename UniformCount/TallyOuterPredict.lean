import UniformCount.TallyOuterDecode
import UniformCount.Predicted
import UniformCount.TrialCut
import UniformCount.PartCompareTrial

/-!
# Expected number of noncommon blocks

The available partition estimates actually yield 6734 K_j + 5760 K_{j+1}.
We also state the rounder bound used by the two-mask estimate.
-/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G]

theorem adjacent_budget [Mul G] (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    partitionCount R a z j + partitionCount R a z (j+1) -
      2 * (newEnt R (Word (j+1)) a z - partitionResEnt R a z j -
        partitionResEnt R a z (j+1)) ≤
      481 * levelK R a z j + 480 * levelK R a z (j+1) := by
  have hdrop : newEnt R (Word j) a z - newEnt R (Word (j+1)) a z ≤ levelK R a z j := by
    rw [newEnt_eq_rate, newEnt_eq_rate]
    linarith only [rate_drop_le_levelK R a z j]
  have hbudget (l : ℕ) :
      partitionCount R a z l - newEnt R (Word l) a z + 2 * partitionResEnt R a z l ≤
        480 * levelK R a z l := by
    linarith only [partitionCount_abs_res_le_levelK R a z l, partitionResEnt_le_levelK_160 R a z l,
      le_abs_self (partitionCount R a z l - newEnt R (Word l) a z)]
  linarith only [hdrop, hbudget j, hbudget (j+1)]

variable [Group G]

theorem predictedCount_le_levelK_sharp (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    predictedCount R a z j ≤ 6734 * levelK R a z j + 5760 * levelK R a z (j+1) := by
  have h := (predictedCount_le R a z j).trans <|
    add_le_add (mixedCount_le_levelK R a z j)
      (mul_le_mul_of_nonneg_left (compare_adjacent R a z j) (by norm_num : (0 : ℝ) ≤ 4))
  linarith only [h, adjacent_budget R a z j]

theorem predictedCount_le_levelK (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    predictedCount R a z j ≤ 7600 * (levelK R a z j + levelK R a z (j+1)) := by
  linarith only [predictedCount_le_levelK_sharp R a z j, levelK_nonneg R a z j,
    levelK_nonneg R a z (j+1)]

theorem mean_missed_le_levelK (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    mean univ (fun p : World R K S G (Word j) × (R → Bit) =>
      (((partition a z p.1).parts \ predicted a z p.1).card : ℝ)) ≤
      7600 * (levelK R a z j + levelK R a z (j+1)) := by
  rw [mean_missed_eq_predictedCount]
  exact predictedCount_le_levelK R a z j

end UniformCount.Trial
