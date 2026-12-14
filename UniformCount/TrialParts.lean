import UniformCount.Trial
import UniformCount.PartValues
import UniformCount.LocalPFRChoice
import UniformCount.LocalPFRRefine

/-! Canonical local choices assembled into a partition of the full set of slots. -/

open Finset
open scoped Classical

namespace UniformCount.Trial
noncomputable section

variable {R K S G C : Type} [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C]
  [Mul G] (a : K) (z : S → K → G)

/-- The input uses the entire posterior, with each mask restricted to U. -/
def onNode (w : World R K S G C) (U : Finset (R × K)) : Parts ↥U :=
  LocalPFR.chooseParts (LocalPFR.single R (prior a z w))
    (fun p (u : ↥U) => next a p u.val)

def partition (w : World R K S G C) : Parts (R × K) :=
  (Parts.ofFun (tags a w)).refine (onNode a z w)

theorem onNode_congr {w w' : World R K S G C} (h : obs a z w = obs a z w') :
    onNode a z w = onNode a z w' := by
  have hprior : prior a z w = prior a z w' := cell_eq_of_eq _ h
  funext U
  unfold onNode
  rw [hprior]

theorem partition_congr {w w' : World R K S G C} (h : obs a z w = obs a z w') :
    partition a z w = partition a z w' := by
  have htags : tags a w = tags a w' := congrArg Prod.snd h
  unfold partition
  rw [htags, onNode_congr a z h]

theorem partition_fits (w : World R K S G C) : (partition a z w).fits (tags a w) := by
  intro i j hij
  exact (Parts.piece_ofFun_iff (tags a w) i j).mp
    ((Parts.ofFun (tags a w)).piece_eq_of_refine (onNode a z w) hij)

theorem partition_card (w : World R K S G C) :
    (partition a z w).parts.card =
      ∑ U ∈ (Parts.ofFun (tags a w)).parts, (onNode a z w U).parts.card :=
  Parts.card_refine _ _

end
end UniformCount.Trial
