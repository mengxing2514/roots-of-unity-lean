import UniformCount.TrialCutDefs
import UniformCount.TrialSwap

/-! Pass from the posterior mean of cut blocks to the mean in the trial. -/

namespace UniformCount.Trial
noncomputable section
open scoped Classical

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G] [Mul G]
    (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ)

theorem mean_cut_eq_cutCount :
    mean (Finset.univ : Finset (World R K S G (Word j))) (fun w =>
      mean (posterior a z w) (fun p => (((partition a z w).cut (next a p)).card : ℝ))) =
    cutCount R a z j := by
  symm
  rw [cutCount, ← Finset.univ_product_univ, mean_product]
  rw [← mean_cell (Finset.univ : Finset (World R K S G (Word j))) (obs a z)]
  apply mean_congr
  intro w _
  rw [posterior, mean_product]
  apply mean_congr
  intro w' hw'
  have he : obs a z w' = obs a z w := (mem_cell.mp hw').2
  rw [← partition_congr a z he]

end
end UniformCount.Trial
