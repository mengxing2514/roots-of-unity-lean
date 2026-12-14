import UniformCount.TrialLocalScale
import UniformCount.MeanCellMajority

/-! A predicted block is a nonempty subset of one source row that occurs
for a strict majority of the independent rotations. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C : Type} [Nonempty R]

def blockRow (a : K) (w : World R K S G C) (t : Finset (R × K)) : R :=
  if h : t.Nonempty then src a w h.choose else Classical.choice (inferInstance : Nonempty R)

@[simp] theorem blockRow_withRotations (a : K) (w : World R K S G C)
    (ω : R → G) (t : Finset (R × K)) :
    blockRow a (withRotations w ω) t = blockRow a w t := rfl

variable [Fintype R] [Fintype K]

def pureBlock (a : K) (w : World R K S G C) (t : Finset (R × K)) : Prop :=
  t.Nonempty ∧ t ⊆ rowSlots a w (blockRow a w t)

@[simp] theorem pureBlock_withRotations (a : K) (w : World R K S G C)
    (ω : R → G) (t : Finset (R × K)) :
    pureBlock a (withRotations w ω) t ↔ pureBlock a w t := Iff.rfl

theorem pureBlock_src {a : K} {w : World R K S G C} {t : Finset (R × K)}
    (ht : pureBlock a w t) {i : R × K} (hi : i ∈ t) :
    src a w i = blockRow a w t := mem_rowSlots.mp (ht.2 hi)

variable [Fintype S] [Fintype G] [Fintype C] [Group G]

def predicted (a : K) (z : S → K → G) (w : World R K S G C) : Finset (Finset (R × K)) :=
  univ.filter fun t => pureBlock a w t ∧
    majorityBit univ (fun ω : R → G =>
      decide (t ∈ (partition a z (withRotations w ω)).parts)) = true

@[simp] theorem predicted_withRotations (a : K) (z : S → K → G)
    (w : World R K S G C) (ω : R → G) :
    predicted a z (withRotations w ω) = predicted a z w := rfl

theorem mem_predicted {a : K} {z : S → K → G} {w : World R K S G C}
    {t : Finset (R × K)} :
    t ∈ predicted a z w ↔ pureBlock a w t ∧
      majorityBit univ (fun ω : R → G =>
        decide (t ∈ (partition a z (withRotations w ω)).parts)) = true := by
  simp only [predicted, mem_filter, mem_univ, true_and]

theorem predicted_pure {a : K} {z : S → K → G} {w : World R K S G C}
    {t : Finset (R × K)} (ht : t ∈ predicted a z w) : pureBlock a w t :=
  (mem_predicted.mp ht).1

theorem predicted_disjoint {a : K} {z : S → K → G} {w : World R K S G C}
    {t u : Finset (R × K)}
    (ht : t ∈ predicted a z w) (hu : u ∈ predicted a z w) (hne : t ≠ u) :
    Disjoint t u := by
  refine disjoint_left.mpr fun i hit hiu => ?_
  have hbad : majorityBit univ (fun ω : R → G =>
      decide (u ∈ (partition a z (withRotations w ω)).parts)) = false := by
    refine majorityBit_incompatible univ_nonempty ?_ (mem_predicted.mp ht).2
    intro ω _ hω
    apply decide_eq_false
    intro huω
    exact hne (((partition a z (withRotations w ω)).unique i).unique
      ⟨of_decide_eq_true hω, hit⟩ ⟨huω, hiu⟩)
  exact Bool.false_ne_true (hbad.symm.trans (mem_predicted.mp hu).2)

theorem card_predicted_row (a : K) (z : S → K → G) (w : World R K S G C) (r : R) :
    ((predicted a z w).filter (fun t => blockRow a w t = r)).card ≤ Fintype.card K := by
  let U := (predicted a z w).filter (fun t => blockRow a w t = r)
  have hd : (↑U : Set (Finset (R × K))).PairwiseDisjoint id := by
    intro t ht u hu hne
    exact predicted_disjoint (mem_filter.mp ht).1 (mem_filter.mp hu).1 hne
  have hsub : U.biUnion id ⊆ rowSlots a w r := by
    intro i hi
    obtain ⟨t, ht, hit⟩ := mem_biUnion.mp hi
    obtain ⟨hpred, hrow⟩ := mem_filter.mp ht
    rw [← hrow]
    exact (predicted_pure hpred).2 hit
  calc
    U.card = ∑ _t ∈ U, 1 := by simp
    _ ≤ ∑ t ∈ U, t.card := sum_le_sum fun _ ht =>
      card_pos.mpr (predicted_pure (mem_filter.mp ht).1).1
    _ = (U.biUnion id).card := (card_biUnion hd).symm
    _ ≤ (rowSlots a w r).card := card_le_card hsub
    _ = Fintype.card K := card_rowSlots a w r

end UniformCount.Trial
