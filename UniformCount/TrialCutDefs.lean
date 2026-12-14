import UniformCount.PartCompareDefs
import UniformCount.PartValues

namespace UniformCount.Trial
noncomputable section
open Finset
open scoped Classical

variable {K S G R C : Type} [Fintype K] [Fintype S] [Fintype G] [Mul G]

/-- Average number of blocks meeting both next-bit classes. -/
def cutCount (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  mean univ (fun p : World R K S G (Word j) × (R → Bit) =>
    (((partition a z p.1).cut (next a p)).card : ℝ))

/-- Blocks containing slots from at least two source rows. -/
def mixed [Fintype R] [Fintype C] (a : K) (z : S → K → G) (w : World R K S G C) :
    Finset (Finset (R × K)) :=
  (partition a z w).parts.filter (fun t => ∃ i ∈ t, ∃ u ∈ t, src a w i ≠ src a w u)

/-- Average number of blocks meeting at least two source rows. -/
def mixedCount (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  mean univ (fun w : World R K S G (Word j) => ((mixed a z w).card : ℝ))

end
end UniformCount.Trial
