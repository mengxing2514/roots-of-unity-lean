module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a common label

Only the labels present in a finite family enter the estimate. The label
type itself may be infinite.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafSelect
open Finset Real
open scoped Classical

variable {α κ : Type} [DecidableEq κ]

theorem keep (s : Finset α) (hs : s.Nonempty) (f : α → κ) (cost : κ → ℝ)
    (hcost : ∑ i ∈ s.image f, exp (-cost i) ≤ 1) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ i, (∀ x ∈ t, f x = i) ∧
      log (s.card : ℝ) ≤ log (t.card : ℝ) + cost i := by
  let T := fun i => s.filter fun x => f x = i
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hex : ∃ i ∈ s.image f, (s.card : ℝ) * exp (-cost i) ≤ (T i).card := by
    by_contra! h
    have hl := Finset.sum_lt_sum_of_nonempty (hs.image f) h
    have ht : (∑ i ∈ s.image f, (T i).card) = s.card :=
      (Finset.card_eq_sum_card_image f s).symm
    rw [← Nat.cast_sum, ht, ← Finset.mul_sum] at hl
    exact hl.not_ge (mul_le_of_le_one_right hp.le hcost)
  obtain ⟨i, _, hi⟩ := hex
  have hpos := mul_pos hp (Real.exp_pos (-cost i))
  have ht : 0 < (T i).card := by exact_mod_cast hpos.trans_le hi
  have hl := Real.log_le_log hpos hi
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  exact ⟨T i, filter_subset _ _, Finset.card_pos.mp ht, i, fun _ h => (mem_filter.mp h).2,
    by linarith only [hl]⟩

theorem common (s : Finset α) (hs : s.Nonempty) (f : α → κ) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ i, (∀ x ∈ t, f x = i) ∧
      log (s.card : ℝ) ≤ log (t.card : ℝ) + log ((s.image f).card : ℝ) := by
  refine keep s hs f (fun _ => log ((s.image f).card : ℝ)) ?_
  have hp : (0 : ℝ) < (s.image f).card := by exact_mod_cast card_pos.mpr (hs.image f)
  rw [sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log hp, mul_inv_cancel₀ hp.ne']

theorem bucket_cost (s : Finset ℕ) :
    ∑ j ∈ s, exp (-((j : ℝ) + 1)) ≤ 1 := by
  have hgeo (k : ℕ) : ∑ j ∈ range k, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  have hsub : s ⊆ range (s.sup id + 1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  have he : (2 : ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ ∑ j ∈ s, (1 / 2 : ℝ) ^ (j + 1) := by
      apply sum_le_sum
      intro j _
      rw [Real.exp_neg, ← Nat.cast_succ, ← mul_one (↑(j + 1) : ℝ), Real.exp_nat_mul, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he _)
    _ ≤ ∑ j ∈ range (s.sup id + 1), (1 / 2 : ℝ) ^ (j + 1) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := by rw [hgeo]; exact sub_le_self _ (by positivity)

end Unity.LeafSelect
end
