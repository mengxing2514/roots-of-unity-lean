import UniformCount.Score
import Mathlib.Data.ZMod.Basic

open scoped Classical
open Finset
noncomputable section

namespace UniformCount

structure Parts (ι : Type) where
  parts : Finset (Finset ι)
  nonempty : ∀ t ∈ parts, t.Nonempty
  unique : ∀ i : ι, ∃! t, t ∈ parts ∧ i ∈ t

namespace Parts
variable {ι α : Type} (P : Parts ι)

def piece (i : ι) := Classical.choose (P.unique i).exists

theorem piece_mem (i : ι) : P.piece i ∈ P.parts :=
  (Classical.choose_spec (P.unique i).exists).1

theorem mem_piece (i : ι) : i ∈ P.piece i :=
  (Classical.choose_spec (P.unique i).exists).2

theorem piece_eq_of_mem {t : Finset ι} (ht : t ∈ P.parts) {i : ι} (hi : i ∈ t) :
    P.piece i = t := (P.unique i).unique ⟨P.piece_mem i, P.mem_piece i⟩ ⟨ht, hi⟩

theorem piece_eq_iff {t : Finset ι} (ht : t ∈ P.parts) {i : ι} :
    P.piece i = t ↔ i ∈ t := by
  constructor
  · rintro rfl
    exact P.mem_piece i
  · exact P.piece_eq_of_mem ht

theorem mem_piece_iff (i j : ι) : i ∈ P.piece j ↔ P.piece i = P.piece j :=
  (P.piece_eq_iff (P.piece_mem j)).symm

def res (x : ι → ZMod 2) : ι → ι → ZMod 2 :=
  fun i j => if P.piece i = P.piece j then x i - x j else 0

theorem res_eq_iff (x y : ι → ZMod 2) :
    P.res x = P.res y ↔ ∀ i j, P.piece i = P.piece j → x i - x j = y i - y j := by
  constructor
  · intro h i j he
    simpa [res, he] using congrFun (congrFun h i) j
  · intro h
    funext i j
    by_cases he : P.piece i = P.piece j
    · simpa [res, he] using h i j he
    · simp [res, he]

variable [Fintype ι]

def ofFun (f : ι → α) : Parts ι where
  parts := (univ.image f).image (fun a => univ.filter (fun i => f i = a))
  nonempty := by
    intro t ht
    rcases mem_image.mp ht with ⟨a, ha, rfl⟩
    rcases mem_image.mp ha with ⟨i, _, rfl⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  unique := by
    intro i
    refine ⟨univ.filter (fun j => f j = f i), ?_, ?_⟩
    · exact ⟨mem_image.mpr ⟨f i, mem_image_of_mem f (mem_univ _), rfl⟩,
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · rintro t ⟨ht, hi⟩
      rcases mem_image.mp ht with ⟨a, ha, rfl⟩
      rw [(mem_filter.mp hi).2]

theorem piece_ofFun (f : ι → α) (i : ι) :
    (ofFun f).piece i = univ.filter (fun j => f j = f i) := by
  apply piece_eq_of_mem
  · exact mem_image.mpr ⟨f i, mem_image_of_mem f (mem_univ _), rfl⟩
  · simp

theorem piece_ofFun_iff (f : ι → α) (i j : ι) :
    (ofFun f).piece i = (ofFun f).piece j ↔ f i = f j := by
  rw [← mem_piece_iff, piece_ofFun]
  simp

theorem card_ofFun (f : ι → α) :
    (ofFun f).parts.card = (univ.image f).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b _ hab
  rcases mem_image.mp ha with ⟨i, _, rfl⟩
  have hi : i ∈ univ.filter (fun j => f j = f i) := by simp
  dsimp only at hab
  rw [hab] at hi
  exact (mem_filter.mp hi).2

theorem parts_eq_image : P.parts = univ.image P.piece := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := P.nonempty t ht
    exact mem_image.mpr ⟨i, mem_univ _, P.piece_eq_of_mem ht hi⟩
  · intro ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact P.piece_mem i

theorem card_le : P.parts.card ≤ Fintype.card ι := by
  rw [P.parts_eq_image]
  exact Finset.card_image_le

end Parts
end UniformCount
