import UniformCount.PredictedDefs
import UniformCount.RootModelBase
import UniformCount.Decision
import UniformCount.EntropyScore

/-! The ordered nonzero common blocks and their prediction costs. -/

namespace UniformCount.Trial

open Finset
open scoped Classical

noncomputable section

variable {R K S G C : Type} [Nonempty R] [Fintype R] [Fintype K]
  [Fintype S] [Fintype G] [Fintype C] [Group G]
  (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)

def kept (w : World R K S G C) (c : C) : Finset (Finset (R × K)) :=
  ((partition a z w).inNode (tags a w) c).filter
    (fun t => t ∈ predicted a z w ∧ blockVal (slotWeight a z ρ acoef w) t ≠ 0)

def nodeList (w : World R K S G C) (c : C) : List (Finset (R × K)) :=
  (kept a z ρ acoef w c).toList

def bColor (x : R → Bit) (r : R) : Bool := decide (x r = 1)

def errorCount (p : World R K S G C × (R → Bit)) : ℝ :=
  ∑ c, (entropyScore.mistakes (blockVal (slotWeight a z ρ acoef p.1))
    (bColor p.2 ∘ blockRow a p.1) (nodeList a z ρ acoef p.1 c) : ℝ)

end
end UniformCount.Trial
