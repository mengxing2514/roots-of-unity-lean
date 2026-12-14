module

public import UnityRelations.RoughGlueCount
public import UnityRelations.RoughGreedy
public import UnityRelations.RoughConnectedProduct
import Mathlib.Tactic.Linarith

/-!
# Choosing a rectangle

Apply the weighted basis estimate to each projection separately, with
one occurrence per parent edge. Every edge outside the rectangle is
charged to at least one of the two omitted vertex sets.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughGlue
open Unity.RoughConnected Finset
open scoped Classical

variable {n d t : ℕ} {δ : ℝ} {X Z B C S : Finset ℂ}

theorem parent_subset (hc : n.Coprime d) (hr : ∀ z ∈ S, z ^ (n*d) = 1)
    (hx : S.image (proj n d) = X) (hz : S.image (proj d n) = Z) :
    S ⊆ rectangle X Z := by
  intro a ha
  subst X Z
  exact mem_image.mpr ⟨(proj n d a, proj d n a),
    mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ ha⟩, proj_mul_proj hc (hr a ha)⟩

theorem flag_card (S B : Finset ℂ) (f : ℂ → ℂ) :
    (S.image f \ B).card ≤ (S.filter fun a => f a ∉ B).card := by
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro a ha
  obtain ⟨h, hb⟩ := mem_sdiff.mp ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx, hb⟩)

theorem exceptional_card (hc : n.Coprime d) (hr : ∀ z ∈ S, z ^ (n*d) = 1)
    (B C : Finset ℂ) :
    (S \ rectangle B C).card ≤ (S.filter fun a => proj n d a ∉ B).card +
      (S.filter fun a => proj d n a ∉ C).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro a ha
  obtain ⟨hs, hp⟩ := mem_sdiff.mp ha
  by_cases hb : proj n d a ∈ B
  · apply mem_union_right
    refine mem_filter.mpr ⟨hs, fun h => hp ?_⟩
    exact mem_image.mpr ⟨(proj n d a, proj d n a),
      mem_product.mpr ⟨hb, h⟩, proj_mul_proj hc (hr a hs)⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hs, hb⟩)

theorem choose_rectangle (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d) (hδ : 0 ≤ δ)
    (hx' : ∀ T : Finset ℂ, T ⊆ X → (1 - δ) * (T.card : ℝ) ≤ rank T)
    (hz' : ∀ T : Finset ℂ, T ⊆ Z → (1 - δ) * (T.card : ℝ) ≤ rank T)
    (hr : ∀ z ∈ S, z ^ (n*d) = 1) (hst : S.card ≤ t)
    (hx : S.image (proj n d) = X) (hz : S.image (proj d n) = Z) :
    ∃ B C : Finset ℂ, B ⊆ X ∧ C ⊆ Z ∧
      LinearIndepOn ℚ id (rectangle B C : Set ℂ) ∧
      (X \ B).card ≤ ⌊2 * δ * t⌋₊ ∧ (Z \ C).card ≤ ⌊2 * δ * t⌋₊ ∧
      (S \ rectangle B C).card ≤ ⌊2 * δ * t⌋₊ := by
  subst X Z
  obtain ⟨B, hb, hi, _, hw⟩ := RoughGreedy.choose (proj n d) S hx'
  obtain ⟨C, hc', hj, _, hw'⟩ := RoughGreedy.choose (proj d n) S hz'
  have hB : ∀ x ∈ B, x ^ n = 1 := by
    intro x h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hb h)
    exact proj_pow hc (hr a ha)
  have hC : ∀ z ∈ C, z ^ d = 1 := by
    intro z h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hc' h)
    exact proj_pow_right hc (hr a ha)
  have htot :
      (S.filter fun a => proj n d a ∉ B).card + (S.filter fun a => proj d n a ∉ C).card
        ≤ ⌊2 * δ * t⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    have hmul : δ * (S.card : ℝ) ≤ δ * t :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hst) hδ
    linarith
  refine ⟨B, C, hb, hc', RoughConnected.rectangle hn hd hc hB hC hi hj,
    (flag_card _ _ _).trans ((Nat.le_add_right _ _).trans htot),
    (flag_card _ _ _).trans ((Nat.le_add_left _ _).trans htot),
    (exceptional_card hc hr B C).trans htot⟩

end Unity.RoughGlue
end
