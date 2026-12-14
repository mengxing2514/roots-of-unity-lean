import UniformCount.TrialParts

namespace UniformCount.Trial

open Finset
open scoped Classical

noncomputable section

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G] [Mul G]

/-- Entropy of the within-part differences given the observed prefix. -/
def partitionResEnt (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  cond (univ : Finset (World R K S G (Word j) × (R → Bit)))
    (fun w => (partition a z w.1).res (next a w)) (fun w => obs a z w.1)

/-- Expected number of parts at level j. -/
def partitionCount (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  mean univ (fun w : World R K S G (Word j) => ((partition a z w).parts.card : ℝ))

end
end UniformCount.Trial
