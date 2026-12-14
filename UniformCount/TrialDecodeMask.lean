import UniformCount.Parts
import UniformCount.TallyDecoder

/-!
Encoding marked blocks in the ambient slot set. Each marked block uses one
slot. An ordered list of distinct blocks reads back the original mask.
-/

namespace UniformCount.Trial.BlockMask

open Finset
open scoped Classical

noncomputable section

variable {ι : Type}

/-- Support of a binary mask indexed by the entries of a list. -/
def marked : List ι → List Bool → Finset ι
  | i :: l, b :: bs => if b then insert i (marked l bs) else marked l bs
  | _, _ => ∅

theorem marked_sub {l : List ι} {bs : List Bool} {i : ι}
    (hi : i ∈ marked l bs) : i ∈ l := by
  induction l generalizing bs with
  | nil => simp [marked] at hi
  | cons j l ih =>
    cases bs with
    | nil => simp [marked] at hi
    | cons b bs =>
      cases b
      · exact List.mem_cons_of_mem j (ih (bs := bs) hi)
      · rw [marked, ite_eq_left rfl] at hi
        exact List.mem_cons.mpr ((mem_insert.mp hi).imp id (fun h => ih h))

theorem marked_card (l : List ι) (bs : List Bool) :
    (marked l bs).card ≤ bs.count true := by
  induction l generalizing bs with
  | nil => simp [marked]
  | cons i l ih =>
    cases bs with
    | nil => simp [marked]
    | cons b bs =>
      cases b
      · simpa [marked, List.count_cons] using ih bs
      · simpa [marked, List.count_cons] using
          (card_insert_le i (marked l bs)).trans (Nat.add_le_add_right (ih bs) 1)

theorem read_marked {l : List ι} {bs : List Bool} (hn : l.Nodup)
    (hlen : bs.length = l.length) :
    l.map (fun i => decide (i ∈ marked l bs)) = bs := by
  induction l generalizing bs with
  | nil =>
    have h : bs = [] := List.length_eq_zero_iff.mp hlen
    rw [h]
    rfl
  | cons i l ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have tail := ih hnd (bs := bs) (by simpa only [List.length_cons, Nat.succ.injEq] using hlen)
      have hhead : i ∉ marked l bs := fun h => hnot (marked_sub h)
      cases b
      · simpa [marked, hhead] using tail
      · have erase : l.map (fun j => decide (j ∈ insert i (marked l bs))) =
            l.map (fun j => decide (j ∈ marked l bs)) := by
          apply List.map_congr_left
          intro j hj
          have he : j ≠ i := fun h => hnot (h ▸ hj)
          simp [he]
        rw [marked, ite_eq_left rfl, List.map_cons, erase, tail]
        simp

/-- A fixed representative depending only on the block. -/
def slot (d : ι) (t : Finset ι) : ι := if h : t.Nonempty then h.choose else d

theorem slot_mem (d : ι) {t : Finset ι} (h : t.Nonempty) : slot d t ∈ t := by
  rw [slot, dite_eq_left h]
  exact h.choose_spec

def mask (d : ι) (A : Finset (Finset ι)) (i : ι) : Bool :=
  decide (i ∈ A.image (slot d))

theorem mask_ones [Fintype ι] (d : ι) (A : Finset (Finset ι)) :
    Tally.ones (mask d A) ≤ (A.card : ℝ) := by
  rw [Tally.ones_eq_card]
  have h : (univ.filter (fun i => mask d A i = true)) = A.image (slot d) := by
    ext i
    simp [mask]
  rw [h]
  exact Nat.cast_le.mpr card_image_le

theorem reads (d : ι) {P : Parts ι} {A : Finset (Finset ι)} (hA : A ⊆ P.parts)
    {t : Finset ι} (ht : t ∈ P.parts) :
    mask d A (slot d t) = true ↔ t ∈ A := by
  rw [mask, decide_eq_true_eq]
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  intro h
  obtain ⟨u, hu, he⟩ := mem_image.mp h
  have h₁ := P.piece_eq_of_mem (hA hu) (slot_mem d (P.nonempty _ (hA hu)))
  have h₂ := P.piece_eq_of_mem ht (slot_mem d (P.nonempty _ ht))
  rw [he, h₂] at h₁
  exact h₁.symm ▸ hu

end
end UniformCount.Trial.BlockMask
