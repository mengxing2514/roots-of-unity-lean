module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Real
open scoped Classical

variable {α κ : Type} [Fintype κ]

/-- Keep one common record, paying its negative logarithmic weight. -/
theorem choose (s : Finset α) (hs : s.Nonempty) (f : α → κ) (w : κ → ℝ)
    (hw : ∀ i, 0 < w i) (hW : ∑ i, w i ≤ 1) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ i, (∀ x ∈ t, f x = i) ∧
      log s.card ≤ log t.card + (-log (w i)) := by
  let T (i : κ) := s.filter fun x => f x = i
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hκ : (univ : Finset κ).Nonempty := ⟨f hs.choose, mem_univ _⟩
  have hex : ∃ i, (s.card : ℝ) * w i ≤ (T i).card := by
    by_contra! h
    have hi := sum_lt_sum_of_nonempty hκ (fun i _ => h i)
    have ht : ∑ i, (T i).card = s.card :=
      (card_eq_sum_card_fiberwise (f := f) (s := s) (t := univ) fun _ _ => mem_univ _).symm
    rw [← Nat.cast_sum, ht, ← mul_sum] at hi
    exact hi.not_ge (mul_le_of_le_one_right hp.le hW)
  obtain ⟨i,hi⟩ := hex
  have hpos := lt_of_lt_of_le (mul_pos hp (hw i)) hi
  have hsmall := Real.log_le_log (mul_pos hp (hw i)) hi
  rw [Real.log_mul hp.ne' (hw i).ne'] at hsmall
  refine ⟨T i,filter_subset _ _, card_pos.mp (by exact_mod_cast hpos), i,
    fun x hx => (mem_filter.mp hx).2, ?_⟩
  exact (le_sub_iff_add_le.mpr hsmall).trans_eq (sub_eq_add_neg _ _)

/-- Unnormalised exponential costs allow the partition sum to be bounded
separately, without assigning any cost to a default route. -/
theorem choose_exp (s : Finset α) (hs : s.Nonempty) (f : α → κ) (cost : κ → ℝ)
    (b : ℝ) (h : ∑ i, exp (-cost i) ≤ exp b) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ x ∈ t, ∀ y ∈ t, f y = f x ∧
      log s.card ≤ log t.card + b + cost (f x) := by
  have hw : ∑ i, exp (-cost i - b) ≤ 1 := by
    simp_rw [exp_sub]
    rw [← sum_div, div_le_one (exp_pos b)]
    exact h
  obtain ⟨t,ht,hn,i,he,hl⟩ := choose s hs f _ (fun i => exp_pos (-cost i - b)) hw
  rw [log_exp] at hl
  refine ⟨t,ht,hn,fun x hx y hy => ⟨(he y hy).trans (he x hx).symm, ?_⟩⟩
  rw [he x hx]
  linarith only [hl]

end Unity.MiddleRoutes
end
