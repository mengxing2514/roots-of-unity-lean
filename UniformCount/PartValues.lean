import UniformCount.Parts

/-! Values, node membership and cuts for a partition of the slots. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {ι C : Type}

/-- Sum of the slot values in a block. -/
def blockVal (v : ι → ℂ) (t : Finset ι) : ℂ := ∑ i ∈ t, v i

namespace Parts

variable (P : Parts ι)

/-- A block is cut when it contains both colours. -/
def cut (x : ι → ZMod 2) : Finset (Finset ι) :=
  P.parts.filter (fun t => ∃ i ∈ t, ∃ j ∈ t, x i ≠ x j)

/-- All blocks contained in node c. -/
def inNode (u : ι → C) (c : C) : Finset (Finset ι) :=
  P.parts.filter (fun t => ∀ i ∈ t, u i = c)

/-- Every block is contained in a single node. -/
def fits (u : ι → C) : Prop :=
  ∀ i j, P.piece i = P.piece j → u i = u j

end Parts
end
end UniformCount
