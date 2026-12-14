import UniformCount.TrialDecodeFlags
import UniformCount.PartEntropyTrial
import Mathlib.Tactic.FinCases

/-!
Recovery of nonzero common blocks. The list is determined by the observation
and the first mask. The second mask then recovers every colour on that list.
-/

namespace UniformCount.Trial

open Finset
open scoped Classical

noncomputable section

variable {R K S G C : Type} [Nonempty R] [Fintype R] [Fintype K]
  [Fintype S] [Fintype G] [Fintype C] [Group G]
  (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)

variable {u v : World R K S G C × (R → Bit)}

theorem predicted_iff_of_missedMask (ho : obs a z u.1 = obs a z v.1)
    (hx : missedMask a z u = missedMask a z v) {t : Finset (R × K)}
    (ht : t ∈ (partition a z u.1).parts) :
    t ∈ predicted a z u.1 ↔ t ∈ predicted a z v.1 := by
  have ht' : t ∈ (partition a z v.1).parts := (partition_congr a z ho) ▸ ht
  apply not_iff_not.mp
  rw [← missedMask_reads a z u ht, ← missedMask_reads a z v ht', hx]

theorem nodeList_eq (ho : obs a z u.1 = obs a z v.1)
    (hx : missedMask a z u = missedMask a z v) (c : C) :
    nodeList a z ρ acoef u.1 c = nodeList a z ρ acoef v.1 c := by
  have htag : tags a u.1 = tags a v.1 := congrArg Prod.snd ho
  unfold nodeList kept
  rw [← partition_congr a z ho, ← htag, ← slotWeight_of_obs a z ρ acoef ho]
  apply congrArg Finset.toList
  apply Finset.filter_congr
  intro t ht
  simp only [Parts.inNode, mem_filter] at ht
  rw [predicted_iff_of_missedMask a z ho hx ht.1]

theorem nodeErrors_eq (ho : obs a z u.1 = obs a z v.1)
    (hx : missedMask a z u = missedMask a z v)
    (hy : wrongMask a z ρ acoef u = wrongMask a z ρ acoef v) (c : C) :
    nodeErrors a z ρ acoef u c = nodeErrors a z ρ acoef v c := by
  rw [← read_errors, ← read_errors, nodeList_eq a z ρ acoef ho hx c, hy]

theorem eq_bit_of_decide {s t : Bit} (h : decide (s = 1) = decide (t = 1)) : s = t := by
  fin_cases s <;> fin_cases t <;> first | rfl | contradiction

theorem node_bit_eq (ho : obs a z u.1 = obs a z v.1)
    (hx : missedMask a z u = missedMask a z v)
    (hy : wrongMask a z ρ acoef u = wrongMask a z ρ acoef v)
    {c : C} {t : Finset (R × K)} (ht : t ∈ nodeList a z ρ acoef u.1 c) :
    u.2 (blockRow a u.1 t) = v.2 (blockRow a v.1 t) := by
  have he := nodeErrors_eq a z ρ acoef ho hx hy c
  unfold nodeErrors at he
  rw [← nodeList_eq a z ρ acoef ho hx c, ← slotWeight_of_obs a z ρ acoef ho] at he
  exact eq_bit_of_decide (entropyScore.errorMask_injective_on_list _ _ he t ht)

theorem next_eq_of_nonzero (ho : obs a z u.1 = obs a z v.1)
    (hx : missedMask a z u = missedMask a z v)
    (hy : wrongMask a z ρ acoef u = wrongMask a z ρ acoef v)
    {t : Finset (R × K)} (ht : t ∈ (partition a z u.1).parts)
    (hp : t ∈ predicted a z u.1) (hn : blockVal (slotWeight a z ρ acoef u.1) t ≠ 0)
    {i : R × K} (hi : i ∈ t) : next a u i = next a v i := by
  have hnode : t ∈ nodeList a z ρ acoef u.1 (tags a u.1 i) := by
    apply (mem_nodeList a z ρ acoef).mpr
    refine ⟨⟨ht, ?_⟩, hp, hn⟩
    intro j hj
    exact partition_fits a z u.1 j i
      (((partition a z u.1).piece_eq_of_mem ht hj).trans
        ((partition a z u.1).piece_eq_of_mem ht hi).symm)
  have hp' := (predicted_iff_of_missedMask a z ho hx ht).mp hp
  change u.2 (src a u.1 i) = v.2 (src a v.1 i)
  rw [pureBlock_src (predicted_pure hp) hi, pureBlock_src (predicted_pure hp') hi]
  exact node_bit_eq a z ρ acoef ho hx hy hnode

end
end UniformCount.Trial
