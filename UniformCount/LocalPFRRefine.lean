import UniformCount.Parts

/-! Refinement by partitions of the subtypes of the separate blocks. -/

open Finset
open scoped Classical

namespace UniformCount.Parts
noncomputable section

variable {ι : Type}

def liftBlock (U : Finset ι) (B : Finset ↥U) : Finset ι :=
  B.image (fun i => i.val)

@[simp] theorem mem_liftBlock (U : Finset ι) (B : Finset ↥U) (i : ↥U) :
    i.val ∈ liftBlock U B ↔ i ∈ B := by
  constructor
  · intro hi
    obtain ⟨j, hj, h⟩ := mem_image.mp hi
    exact (Subtype.ext h : j = i) ▸ hj
  · exact fun hi => mem_image_of_mem Subtype.val hi

theorem liftBlock_subset (U : Finset ι) (B : Finset ↥U) : liftBlock U B ⊆ U := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := mem_image.mp hi
  exact j.property

theorem liftBlock_injective (U : Finset ι) : Function.Injective (liftBlock U) := by
  intro B D h
  ext i
  rw [← mem_liftBlock U B i, ← mem_liftBlock U D i, h]

variable (P : Parts ι) (Q : ∀ U : Finset ι, Parts ↥U)

def blocks (U : Finset ι) : Finset (Finset ι) := (Q U).parts.image (liftBlock U)

theorem block_subset {U B : Finset ι} (h : B ∈ blocks Q U) : B ⊆ U := by
  obtain ⟨D, -, rfl⟩ := mem_image.mp h
  exact liftBlock_subset U D

theorem block_nonempty {U B : Finset ι} (h : B ∈ blocks Q U) : B.Nonempty := by
  obtain ⟨D, hD, rfl⟩ := mem_image.mp h
  exact ((Q U).nonempty D hD).image _

/-- Each old block can use a different partition, on its own subtype. -/
def refine : Parts ι where
  parts := P.parts.biUnion (blocks Q)
  nonempty := by
    intro B hB
    obtain ⟨U, -, hu⟩ := mem_biUnion.mp hB
    exact block_nonempty Q hu
  unique := by
    intro i
    let j : ↥(P.piece i) := ⟨i, P.mem_piece i⟩
    let T := Q (P.piece i)
    refine ⟨liftBlock (P.piece i) (T.piece j), ⟨?_, ?_⟩, ?_⟩
    · exact mem_biUnion.mpr ⟨P.piece i, P.piece_mem i,
        mem_image_of_mem (liftBlock _) (T.piece_mem j)⟩
    · exact (mem_liftBlock _ _ j).mpr (T.mem_piece j)
    · rintro B ⟨hB, hi⟩
      obtain ⟨U, hU, hu⟩ := mem_biUnion.mp hB
      have h : P.piece i = U := P.piece_eq_of_mem hU (block_subset Q hu hi)
      subst U
      obtain ⟨D, hD, rfl⟩ := mem_image.mp hu
      have he := T.piece_eq_of_mem hD ((mem_liftBlock _ _ j).mp hi)
      rw [he]

theorem mem_refine (B : Finset ι) :
    B ∈ (P.refine Q).parts ↔ ∃ U ∈ P.parts, B ∈ blocks Q U :=
  mem_biUnion

theorem piece_refine {U : Finset ι} (hU : U ∈ P.parts) (i : ↥U) :
    (P.refine Q).piece i.val = liftBlock U ((Q U).piece i) := by
  apply piece_eq_of_mem
  · exact (P.mem_refine Q _).mpr ⟨U, hU,
      mem_image_of_mem (liftBlock U) ((Q U).piece_mem i)⟩
  · exact (mem_liftBlock U _ i).mpr ((Q U).mem_piece i)

theorem piece_refine_subset (i : ι) : (P.refine Q).piece i ⊆ P.piece i := by
  have he := P.piece_refine Q (P.piece_mem i) ⟨i, P.mem_piece i⟩
  change (P.refine Q).piece i = _ at he
  rw [he]
  exact liftBlock_subset _ _

theorem piece_eq_of_refine {i j : ι}
    (h : (P.refine Q).piece i = (P.refine Q).piece j) : P.piece i = P.piece j := by
  apply (P.mem_piece_iff i j).mp
  apply P.piece_refine_subset Q j
  rw [← h]
  exact (P.refine Q).mem_piece i

theorem card_refine :
    (P.refine Q).parts.card = ∑ U ∈ P.parts, (Q U).parts.card := by
  change (P.parts.biUnion (blocks Q)).card = _
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun U _ => Finset.card_image_of_injective _ (liftBlock_injective U)
  · intro U hU V hV hne
    apply Finset.disjoint_left.mpr
    intro B hB hB'
    obtain ⟨i, hi⟩ := block_nonempty Q hB
    exact hne ((P.piece_eq_of_mem hU (block_subset Q hB hi)).symm.trans
      (P.piece_eq_of_mem hV (block_subset Q hB' hi)))

end
end UniformCount.Parts
