import UniformCount.DenseDefs
import UnityRelations.MergedAxesMertens

/-! Numerical cost of lifting the primes at most 2^64. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Dense

private def price (p : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) - 1)

private theorem price_ge_one {p : ℕ} (hp : Nat.Prime p) : 1 ≤ price p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [price, le_div_iff₀ (by linarith : (0 : ℝ) < p - 1)]
  linarith

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  calc
    _ ≤ Real.exp (Real.log 2 + Real.log 2) := Real.exp_le_exp.mpr
      (by linarith only [Unity.MergedAxes.half_le_log_two])
    _ = 4 := by rw [Real.exp_add, Real.exp_log (by norm_num)]; norm_num

private theorem cutoff_log : Real.log (2 * (cutoff : ℝ)) ≤ 65 := by
  have he : 2 * (cutoff : ℝ) = (2 : ℝ) ^ 65 := by norm_num [cutoff]
  rw [he, Real.log_pow]
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num
  linarith

private theorem price_product_bound (A : Finset ℕ) (hA : A ⊆ cutoff.primesLE) :
    (∏ p ∈ A, price p) ≤ (2 : ℝ)^14 := by
  have hge : ∀ p ∈ cutoff.primesLE, 1 ≤ price p :=
    fun _ hp => price_ge_one (Nat.mem_primesLE.mp hp).2
  have hpos : ∀ p ∈ A, 0 < price p :=
    fun p hp => lt_of_lt_of_le zero_lt_one (hge p (hA hp))
  have hlog : Real.log (∏ p ∈ A, price p) ≤ 1 + Real.log (20 * Real.log (2 * cutoff)) := by
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    exact (sum_le_sum_of_subset_of_nonneg hA (fun p hp _ =>
      Real.log_nonneg (hge p hp))).trans (Unity.MergedAxes.mertens cutoff (by norm_num [cutoff]))
  have harg : 0 < 20 * Real.log (2 * (cutoff : ℝ)) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num [cutoff]))
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (prod_pos hpos), Real.exp_add, Real.exp_log harg] at h
  calc
    _ ≤ _ := h
    _ ≤ 4 * (20 * (65 : ℝ)) := mul_le_mul exp_one_le_four
      (mul_le_mul_of_nonneg_left cutoff_log (by norm_num)) harg.le (by norm_num)
    _ ≤ _ := by norm_num

/-- The entire loss from the small primes, expressed in integers. -/
theorem small_prime_product_bound (A : Finset ℕ) (hA : A ⊆ cutoff.primesLE) :
    (∏ p ∈ A, p) ≤ (∏ p ∈ A, (p - 1)) * 2 ^ 14 := by
  have hp : ∀ p ∈ A, 1 < p := fun p ha => (Nat.mem_primesLE.mp (hA ha)).2.one_lt
  have hpos : 0 < ∏ p ∈ A, (p - 1) := prod_pos fun p ha => Nat.sub_pos_of_lt (hp p ha)
  have hprice :
      ((∏ p ∈ A, p : ℕ) : ℝ) / ((∏ p ∈ A, (p - 1) : ℕ) : ℝ) =
        ∏ p ∈ A, price p := by
    rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    apply prod_congr rfl
    intro p ha
    rw [Nat.cast_sub (hp p ha).le, Nat.cast_one]
    rfl
  have hr := price_product_bound A hA
  rw [← hprice, div_le_iff₀ (Nat.cast_pos.mpr hpos), mul_comm] at hr
  exact_mod_cast hr

end UniformCount.Dense
