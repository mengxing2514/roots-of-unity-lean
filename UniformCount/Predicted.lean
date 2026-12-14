import UniformCount.PredictedVote
import UniformCount.PredictedAverage

/-! The global expected number of partition blocks omitted by the prediction. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C : Type} [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C]

/-- Fresh rotations and an independent new bit vector may be averaged in either order. -/
theorem mean_withRotations_next {D : Type} [Fintype D] [Nonempty G]
    (F : World R K S G C × D → ℝ) :
    mean univ (fun w : World R K S G C => mean univ (fun d : D =>
      mean univ (fun ω : R → G => F (withRotations w ω, d)))) = mean univ F := by
  calc
    _ = mean univ (fun d : D => mean univ (fun w : World R K S G C => F (w, d))) := by
      rw [mean_comm]
      apply mean_congr
      intro d _
      exact mean_withRotations (fun w : World R K S G C => F (w, d))
    _ = _ := by
      rw [mean_comm]
      exact (mean_product univ univ F).symm.trans
        (congrArg (fun s => mean s F) univ_product_univ)

variable [Group G]

/-- Mean size of the one-sided difference between the inferred and predicted families. -/
def predictedCount (R : Type) [Fintype R] [Nonempty R] (a : K) (z : S → K → G)
    (j : ℕ) : ℝ :=
  mean univ (fun w : World R K S G (Word j) =>
    (((partition a z w).parts \ predicted a z w).card : ℝ))

theorem mean_missed_eq_predictedCount (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    mean univ (fun p : World R K S G (Word j) × (R → Bit) =>
      (((partition a z p.1).parts \ predicted a z p.1).card : ℝ)) =
    predictedCount R a z j := by
  rw [← univ_product_univ, mean_product]
  simp only [mean_const univ_nonempty, predictedCount]

/-- Global missed-block estimate. Every mixed block contributes at most one.
For pure blocks, the same-side prediction costs four times the two differences
of the adjacent partitions. -/
theorem predictedCount_le (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    predictedCount R a z j ≤ mixedCount R a z j +
      4 * mean univ (fun p : World R K S G (Word j) × (R → Bit) =>
        (((partition a z p.1).parts \ (partition a z (worldSuccEquiv R K S G j p)).parts).card : ℝ)
        + ((partition a z (worldSuccEquiv R K S G j p)).parts \ (partition a z p.1).parts).card) := by
  let miss := fun w : World R K S G (Word j) =>
    (((partition a z w).parts \ predicted a z w).card : ℝ)
  let mix := fun w : World R K S G (Word j) => ((mixed a z w).card : ℝ)
  let cost := fun p : World R K S G (Word j) × (R → Bit) => adjacentCost a z p
  change mean univ miss ≤ mean univ mix + 4 * mean univ cost
  rw [← mean_withRotations miss, ← mean_withRotations mix, ← mean_withRotations_next cost,
    ← mean_const_mul, ← mean_add]
  exact mean_mono fun w _ => missed_rotation_le a z w

end UniformCount.Trial
