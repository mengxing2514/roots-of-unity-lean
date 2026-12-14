module

public import UnityRelations.RoughSplitDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Size and counting estimates for a binary tree of projections -/

@[expose] public section
noncomputable section
namespace Unity.RoughTree
open Finset Unity.RoughSplit
open scoped Classical

def loss (n : ℕ) (y : ℝ) : ℝ :=
  Real.log (4 * (n : ℝ)) / ((y - 1) * Real.log (y - 1))

/-- A tree of depth at most D is enough for any nonempty list of at most
2^D primes. The two children need not have the same number of primes. -/
theorem halves {P : Finset ℕ} {D : ℕ} (h : 2 ≤ P.card) (hd : P.card ≤ 2 ^ (D+1)) :
    ∃ A B : Finset ℕ, A ∪ B = P ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      A.card ≤ 2 ^ D ∧ B.card ≤ 2 ^ D := by
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq (Nat.div_le_self P.card 2)
  have hb := card_sdiff_of_subset hA
  rw [pow_succ] at hd
  exact ⟨A, P \ A, union_sdiff_of_subset hA, disjoint_sdiff, card_pos.mp (by omega),
    card_pos.mp (by omega), by omega, by omega⟩

theorem fibres {α β : Type*} [DecidableEq β] (F : Finset α) (f : α → β) {u v : ℝ}
    (hv : 0 ≤ v) (hu : ((F.image f).card : ℝ) ≤ u)
    (hf : ∀ b ∈ F.image f, ((F.filter fun x => f x = b).card : ℝ) ≤ v) :
    (F.card : ℝ) ≤ u * v := by
  calc
    (F.card : ℝ) = ∑ b ∈ F.image f, ((F.filter fun x => f x = b).card : ℝ) := by
      rw [← Nat.cast_sum, ← card_eq_sum_card_image]
    _ ≤ ∑ _ ∈ F.image f, v := sum_le_sum hf
    _ = ((F.image f).card : ℝ) * v := by rw [sum_const, nsmul_eq_mul]
    _ ≤ u * v := mul_le_mul_of_nonneg_right hu hv

theorem pair_card {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (F : Finset α) (f : α → β) (g : α → γ)
    (s : Finset β) (t : Finset γ) (h : ∀ x ∈ F, f x ∈ s ∧ g x ∈ t) :
    (F.image (fun x => (f x, g x))).card ≤ s.card * t.card := by
  rw [← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
  exact mem_product.mpr (h x hx)

def cost (δ : ℝ) (D l : ℕ) : ℝ := 14 * ((D : ℝ) + 1) * δ * l / (1 - δ)^D

theorem cost_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (D l : ℕ) :
    0 ≤ cost δ D l := by
  have : 0 < 1 - δ := sub_pos.mpr h1
  unfold cost
  positivity

end Unity.RoughTree
end
