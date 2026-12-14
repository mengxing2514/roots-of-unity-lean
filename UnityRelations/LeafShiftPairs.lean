module

public import UnityRelations.LeafEnergyPairs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The zero difference maximizes a repeated sample count -/

@[expose] public section
noncomputable section
namespace Unity.LeafShift
open Unity.LeafEnergy Finset
open scoped Classical

variable {α V : Type*} [Fintype α]

private theorem freq_pair (x : α → V) (f : V → V → ℝ) :
    (∑ i, ∑ j, f (x i) (x j)) =
      ∑ z ∈ univ.image x, ∑ w ∈ univ.image x, hits x z * hits x w * f z w := by
  rw [← sum_by_hits x (fun z => ∑ j, f z (x j))]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_by_hits x (f z), mul_sum]
  exact sum_congr rfl fun w _ => (mul_assoc _ _ _).symm

private theorem by_row (S : Finset V) (m Q : V → ℝ) (g : V → V → V)
    (hi : ∀ z, Function.Injective (g z)) (hn : ∀ y, 0 ≤ Q y) (hs : HasSum Q 1) :
    (∑ z ∈ S, ∑ w ∈ S, (m z)^2 * Q (g z w)) ≤ ∑ z ∈ S, (m z)^2 := by
  refine sum_le_sum fun z _ => ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  have h := hs.summable.sum_le_tsum (S.image (g z)) (fun y _ => hn y)
  rw [sum_image (hi z).injOn] at h
  exact h.trans hs.tsum_eq.le

/-- Weighted differences of independent samples have total mass at most
the number of equal pairs, for any probability mass function on the group. -/
theorem weighted_le_pairs [AddCommGroup V] (x : α → V) (Q : V → ℝ)
    (hn : ∀ y, 0 ≤ Q y) (hs : HasSum Q 1) :
    (∑ i, ∑ j, Q (x i-x j)) ≤ (pairs x : ℝ) := by
  rw [freq_pair x (fun z w => Q (z-w)), pairs_eq_sum_sq]
  let S := univ.image x
  let m := hits x
  have h₁ := by_row S m Q (fun z w => z-w) (fun _ _ _ h => sub_right_inj.mp h) hn hs
  have h₂ := by_row S m Q (fun z w => w-z) (fun _ _ _ h => sub_left_inj.mp h) hn hs
  rw [sum_comm] at h₂
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [two_mul (∑ z ∈ S, (m z)^2)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  change 2 * (m z * m w * Q (z-w)) ≤ m z ^ 2 * Q (z-w) + m w ^ 2 * Q (z-w)
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (m z-m w)]) (hn _)

end Unity.LeafShift
end
