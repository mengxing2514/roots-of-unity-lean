import UniformCount.Score

/-! Entropy in bits of observations on a finite uniform sample.
The functions are total, with the empty sample assigned zero entropy. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {Ω α β : Type}

def bitLog (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log 2

def mean (s : Finset Ω) (f : Ω → ℝ) : ℝ := (∑ w ∈ s, f w) / (s.card : ℝ)

def cell (s : Finset Ω) (x : Ω → α) (w : Ω) : Finset Ω :=
  s.filter (fun v => x v = x w)

def ent (s : Finset Ω) (x : Ω → α) : ℝ :=
  bitLog s.card - mean s (fun w => bitLog (cell s x w).card)

def cond (s : Finset Ω) (x : Ω → α) (z : Ω → β) : ℝ :=
  ent s (fun w => (x w, z w)) - ent s z

end
end UniformCount
