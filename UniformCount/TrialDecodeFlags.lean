import UniformCount.TrialDecodeDefs
import UniformCount.TrialDecodeMask

/-! The two slot masks for blocks outside the predictions and mistakes. -/

namespace UniformCount.Trial

open Finset
open scoped Classical

noncomputable section

variable {R K S G C : Type} [Nonempty R] [Fintype R] [Fintype K]
  [Fintype S] [Fintype G] [Fintype C] [Group G]
  (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)

local notation "Draw" => World R K S G C × (R → Bit)

def defaultSlot (R : Type) [Nonempty R] (a : K) : R × K :=
  (Classical.choice inferInstance, a)

def missedMask (p : Draw) : R × K → Bool :=
  BlockMask.mask (defaultSlot R a) ((partition a z p.1).parts \ predicted a z p.1)

def nodeErrors (p : Draw) (c : C) : List Bool :=
  entropyScore.errorMask (blockVal (slotWeight a z ρ acoef p.1))
    (bColor p.2 ∘ blockRow a p.1) (nodeList a z ρ acoef p.1 c)

def errorBlocks (p : Draw) : Finset (Finset (R × K)) :=
  univ.biUnion (fun c => BlockMask.marked (nodeList a z ρ acoef p.1 c)
    (nodeErrors a z ρ acoef p c))

def wrongMask (p : Draw) : R × K → Bool :=
  BlockMask.mask (defaultSlot R a) (errorBlocks a z ρ acoef p)

theorem missedMask_ones (p : Draw) :
    Tally.ones (missedMask a z p) ≤
      (((partition a z p.1).parts \ predicted a z p.1).card : ℝ) :=
  BlockMask.mask_ones _ _

theorem wrongMask_ones (p : Draw) :
    Tally.ones (wrongMask a z ρ acoef p) ≤ errorCount a z ρ acoef p := by
  apply (BlockMask.mask_ones (defaultSlot R a) (errorBlocks a z ρ acoef p)).trans
  unfold errorBlocks errorCount
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  exact card_biUnion_le.trans (sum_le_sum (fun c _ => BlockMask.marked_card _ _))

theorem missedMask_reads (p : Draw) {t : Finset (R × K)} (ht : t ∈ (partition a z p.1).parts) :
    missedMask a z p (BlockMask.slot (defaultSlot R a) t) = true ↔ t ∉ predicted a z p.1 := by
  unfold missedMask
  have sub : (partition a z p.1).parts \ predicted a z p.1 ⊆ (partition a z p.1).parts :=
    sdiff_subset
  rw [BlockMask.reads _ sub ht]
  exact ⟨fun h => (mem_sdiff.mp h).2, fun h => mem_sdiff.mpr ⟨ht, h⟩⟩

theorem mem_nodeList {w : World R K S G C} {t : Finset (R × K)} {c : C} :
    t ∈ nodeList a z ρ acoef w c ↔
      (t ∈ (partition a z w).parts ∧ ∀ i ∈ t, tags a w i = c) ∧
        t ∈ predicted a z w ∧ blockVal (slotWeight a z ρ acoef w) t ≠ 0 := by
  simp only [nodeList, kept, mem_toList, mem_filter, Parts.inNode]

theorem errorBlocks_sub (p : Draw) :
    errorBlocks a z ρ acoef p ⊆ (partition a z p.1).parts := by
  intro t ht
  obtain ⟨c, _, hm⟩ := mem_biUnion.mp ht
  exact ((mem_nodeList a z ρ acoef).mp (BlockMask.marked_sub hm)).1.1

theorem wrongMask_reads (p : Draw) (c : C) {t : Finset (R × K)}
    (ht : t ∈ nodeList a z ρ acoef p.1 c) :
    wrongMask a z ρ acoef p (BlockMask.slot (defaultSlot R a) t) = true ↔
      t ∈ BlockMask.marked (nodeList a z ρ acoef p.1 c) (nodeErrors a z ρ acoef p c) := by
  have member := (mem_nodeList a z ρ acoef).mp ht
  unfold wrongMask
  rw [BlockMask.reads _ (errorBlocks_sub a z ρ acoef p) member.1.1]
  refine ⟨?_, fun h => mem_biUnion.mpr ⟨c, mem_univ _, h⟩⟩
  intro hm
  obtain ⟨d, _, hd⟩ := mem_biUnion.mp hm
  have member' := (mem_nodeList a z ρ acoef).mp (BlockMask.marked_sub hd)
  obtain ⟨i, hi⟩ := (partition a z p.1).nonempty t member.1.1
  have he : c = d := (member.1.2 i hi).symm.trans (member'.1.2 i hi)
  rw [he]
  exact hd

private theorem map_marked {ι : Type} {l : List ι} {bs : List Bool} (hn : l.Nodup)
    (hlen : bs.length = l.length) (g : ι → Bool)
    (hg : ∀ i ∈ l, g i = true ↔ i ∈ BlockMask.marked l bs) :
    l.map g = bs := by
  refine Eq.trans ?_ (BlockMask.read_marked hn hlen)
  apply List.map_congr_left
  intro i hi
  exact Bool.eq_iff_iff.mpr ((hg i hi).trans decide_eq_true_iff.symm)

/-- Reading the second mask in node order gives exactly the prediction errors. -/
theorem read_errors (p : Draw) (c : C) :
    (nodeList a z ρ acoef p.1 c).map
      (fun t => wrongMask a z ρ acoef p (BlockMask.slot (defaultSlot R a) t)) =
        nodeErrors a z ρ acoef p c := by
  have nd : (nodeList a z ρ acoef p.1 c).Nodup := nodup_toList _
  have len : (nodeErrors a z ρ acoef p c).length = (nodeList a z ρ acoef p.1 c).length :=
    entropyScore.errorMask_length _ _ _
  exact map_marked nd len _ (fun _ ht => wrongMask_reads a z ρ acoef p c ht)

end
end UniformCount.Trial
