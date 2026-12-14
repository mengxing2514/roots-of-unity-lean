module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Sum bounded initial terms and a reciprocal square tail. -/
namespace Unity.SampledRank
open Finset

private theorem reciprocal_step {b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x) :
    b / (x+1)^2 ≤ b / x - b / (x+1) := by
  field_simp
  linarith only [hb]

theorem sum_head_tail (f : ℕ → ℝ) {a b : ℝ} (hb : 0 ≤ b)
    (hn : ∀ j, 0 ≤ f j) (head : ∀ j, f j ≤ a)
    (tail : ∀ j : ℕ, 0 < j → f j ≤ b / (j : ℝ)^2)
    (T K : ℕ) (hT : 0 < T) :
    (∑ j ∈ range K, f j) ≤ ((T : ℝ)+1)*a + b/T := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have bound (n : ℕ) : (∑ j ∈ range (T+1+n), f j) ≤
      ((T : ℝ)+1)*a + b/T - b/((T : ℝ)+n) := by
    induction n with
    | zero =>
      rw [Nat.add_zero,Nat.cast_zero,add_zero,add_sub_cancel_right]
      exact (sum_le_sum fun j _ => head j).trans_eq (by simp)
    | succ n ih =>
      rw [← Nat.add_assoc,sum_range_succ,Nat.cast_succ,← add_assoc (T : ℝ)]
      have he := tail (T+1+n) (by omega)
      rw [show T+1+n = T+n+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one] at he
      have htail := he.trans (reciprocal_step hb (by positivity))
      rw [show T+1+n = T+n+1 by omega] at ih ⊢
      linarith only [ih,htail]
  have hsub := range_mono (show K ≤ T+1+K by omega)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hn j)).trans
    ((bound K).trans (sub_le_self _ (by positivity)))

end Unity.SampledRank
