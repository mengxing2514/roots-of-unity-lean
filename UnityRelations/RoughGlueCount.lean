module

public import UnityRelations.RoughConnectedDefs
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Counting the records at a split

Each record contains the exceptional edges, the omitted vertices of
each child, and a set of positions for the zero pattern.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughGlue
open Finset
open scoped Classical

def small (U : Finset ℂ) (m : ℕ) : Finset (Finset ℂ) :=
  U.powerset.filter fun A => A.card ≤ m

theorem mem_small {A U : Finset ℂ} {m : ℕ} :
    A ∈ small U m ↔ A ⊆ U ∧ A.card ≤ m := by
  simp only [small, mem_filter, mem_powerset]

theorem card_small (U : Finset ℂ) (m : ℕ) : (small U m).card ≤ (U.card + 1)^m := by
  induction m with
  | zero =>
    have he : small U 0 = {∅} := by
      ext A
      simp [mem_small]
      rintro rfl
      exact empty_subset _
    simp [he]
  | succ m ih =>
    let f : ℂ × Finset ℂ → Finset ℂ := fun p => insert p.1 p.2
    have hs : small U (m + 1) ⊆ (U ×ˢ small U m).image f ∪ small U m := by
      intro A ha
      obtain ⟨hsub, hcard⟩ := mem_small.mp ha
      rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact mem_union_right _ (mem_small.mpr ⟨hsub, by simp⟩)
      · refine mem_union_left _ (mem_image.mpr ⟨(x, A.erase x), ?_, insert_erase hx⟩)
        exact mem_product.mpr ⟨hsub hx, mem_small.mpr
          ⟨(erase_subset _ _).trans hsub, Nat.le_of_succ_le_succ ((card_erase_add_one hx).le.trans hcard)⟩⟩
    calc
      _ ≤ _ := card_le_card hs
      _ ≤ _ := card_union_le _ _
      _ ≤ (U ×ˢ small U m).card + (small U m).card := Nat.add_le_add_right card_image_le _
      _ = (U.card + 1) * (small U m).card := by rw [card_product, add_mul, one_mul]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

def rectangle (X Z : Finset ℂ) : Finset ℂ :=
  (X ×ˢ Z).image fun p => p.1 * p.2

theorem rectangle_mono {B C X Z : Finset ℂ} (hB : B ⊆ X) (hC : C ⊆ Z) :
    rectangle B C ⊆ rectangle X Z := by
  apply image_mono
  intro p hp
  exact mem_product.mpr ⟨hB (mem_product.mp hp).1, hC (mem_product.mp hp).2⟩

abbrev Record := Finset ℂ × Finset ℂ × Finset ℂ × Finset ℂ

def records (X Z : Finset ℂ) (m : ℕ) : Finset Record :=
  small (rectangle X Z) m ×ˢ small X m ×ˢ small Z m ×ˢ small (rectangle X Z) m

theorem card_records {X Z : Finset ℂ} {N : ℕ} (hx : X.card ≤ N) (hz : Z.card ≤ N)
    (m : ℕ) : (records X Z m).card ≤ (N + 1)^(6*m) := by
  have hgrid : (rectangle X Z).card ≤ N*N := by
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul hx hz
  have hg : (small (rectangle X Z) m).card ≤ (N+1)^(2*m) := by
    rw [pow_mul]
    apply (card_small _ _).trans
    apply Nat.pow_le_pow_left
    rw [add_sq, one_pow, sq]
    omega
  have hX := (card_small X m).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) m)
  have hZ := (card_small Z m).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hz 1) m)
  simp only [records, card_product]
  apply (Nat.mul_le_mul hg (Nat.mul_le_mul hX (Nat.mul_le_mul hZ hg))).trans
  rw [← pow_add, ← pow_add, ← pow_add]
  exact le_of_eq (congrArg ((N + 1) ^ ·) (by omega))

end Unity.RoughGlue
end
