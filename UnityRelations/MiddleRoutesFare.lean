module

public import UnityRelations.MiddleRoutesWeights
public import UnityRelations.MiddleRoutesSlots
public import UnityRelations.MiddleRoutesChoose

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis
open scoped Classical

open Real

variable {p : ℕ}

/-- A slot sent to its own row costs nothing. Other destinations are
charged for both the original and destination indices. -/
def fare (i j : Fin p) : ℝ := if i = j then 0 else (i.val : ℝ) + j.val

theorem decay_bound (i : Fin p) : exp (-(i.val : ℝ)) ≤ decay i := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [Real.exp_neg, ← mul_one (i.val : ℝ), Real.exp_nat_mul]
  unfold decay
  rw [inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_left₀ (by norm_num) h i.val)

theorem fare_sum (i : Fin p) : (∑ j, exp (-fare i j)) ≤ exp (2 * decay i) := by
  have hp (i : Fin p) : 0 ≤ decay i := by unfold decay; positivity
  calc
    _ ≤ ∑ j, ((if i = j then (1:ℝ) else 0) + decay i * decay j) := by
      refine sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · simp only [fare, h, ite_true, neg_zero, exp_zero]
        exact le_add_of_nonneg_right (mul_nonneg (hp _) (hp _))
      · rw [fare, ite_eq_right h, ite_eq_right h, zero_add, neg_add, exp_add]
        exact mul_le_mul (decay_bound i) (decay_bound j) (exp_pos _).le (hp _)
    _ = 1 + decay i * ∑ j : Fin p, decay j := by rw [sum_add_distrib, ← mul_sum]; simp
    _ ≤ 2 * decay i + 1 := by
      rw [add_comm, mul_comm 2]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (total_decay p) (hp _)) _
    _ ≤ _ := Real.add_one_le_exp _

theorem exp_cost_pi {ι : Type} [DecidableEq ι] [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (c : ∀ i, κ i → ℝ) (b : ι → ℝ) (h : ∀ i, (∑ j, exp (-c i j)) ≤ exp (b i)) :
    ∑ f : ∀ i, κ i, exp (-(∑ i, c i (f i))) ≤ exp (∑ i, b i) := by
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [← Fintype.prod_sum (fun i j => exp (-c i j))]
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => (exp_pos _).le)) (fun i _ => h i)

/-- Rewrite the cost of all occurrences as a sum over destinations. -/
theorem fare_alloc {γ : Type} (i : Fin p) (M : Multiset γ) (f : M → Fin p) :
    (∑ x, fare i (f x)) = ∑ j, fare i j * (alloc M f j).card := by
  simp only [alloc, Multiset.card_sum, Nat.cast_sum, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin p))) (t := (univ : Finset M))]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (f x) (mem_univ _)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

end Unity.MiddleRoutes
end
