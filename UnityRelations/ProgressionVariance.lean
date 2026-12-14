module

public import UnityRelations.ProgressionVarianceWindow
public import UnityRelations.ProgressionVarianceGood

/-! Variance on an arbitrary translated T by T progression, with the good
pair indicator inside the uniform average. -/

@[expose] public section
noncomputable section

open Finset

namespace Unity.ProgressionVariance

variable {m : ℕ} [NeZero m]

theorem frequency_bound (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (hT : 0 < T) (r : ZMod m) :
    (∑ B, ∑ C, if Good B C then ‖centered f T j₀ k₀ B C r‖^2 else 0) ≤
      3 / (T : ℝ)^2 * (m : ℝ)^2 * ‖coefficient f r‖^2 := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  by_cases hr : r = 0
  · subst r
    simp only [centered, ite_true, norm_zero, zero_pow (by decide : 2 ≠ 0), ite_self, sum_const_zero]
    positivity
  calc
    _ = ‖coefficient f r‖^2 / (T : ℝ)^4 *
        ∑ B, ∑ C, if Good B C then energy r T B * energy r T C else 0 := by
      simp only [centered_norm hr, mul_sum, mul_ite, mul_zero]
    _ ≤ ‖coefficient f r‖^2 / (T : ℝ)^4 * (3 * (m : ℝ)^2 * (T : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (kernel_sum_le hr T) (by positivity)
    _ = _ := by field_simp

/-- Unnormalized form, suitable for summing over Gram matrix entries. -/
theorem window_sum_le (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (hT : 0 < T) :
    (∑ B, ∑ C, ∑ A, if Good B C then ‖window f T j₀ k₀ A B C - avg f‖^2 else 0) ≤
      3 / (T : ℝ)^2 * (m : ℝ)^2 * ∑ x, ‖f x‖^2 := by
  let g (B C r : ZMod m) := if Good B C then ‖centered f T j₀ k₀ B C r‖^2 else 0
  have per (B C : ZMod m) :
      (∑ A, if Good B C then ‖window f T j₀ k₀ A B C - avg f‖^2 else 0) =
        (m : ℝ) * ∑ r, g B C r := by
    by_cases h : Good B C
    · simpa only [g, ite_eq_left h] using (parseval_window f T j₀ k₀ hT B C)
    · simp [h, g]
  have he : (∑ B, ∑ C, ∑ r, g B C r) = ∑ r, ∑ B, ∑ C, g B C r := by
    refine Eq.trans ?_ (sum_comm (f := fun B r => ∑ C, g B C r))
    exact sum_congr rfl fun _ _ => sum_comm
  calc
    _ = (m : ℝ) * ∑ B, ∑ C, ∑ r, g B C r := by simp only [per, mul_sum]
    _ = (m : ℝ) * ∑ r, ∑ B, ∑ C, g B C r := by rw [he]
    _ ≤ (m : ℝ) * ∑ r, (3 / (T : ℝ)^2 * (m : ℝ)^2 * ‖coefficient f r‖^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => frequency_bound f T j₀ k₀ hT r)
        (Nat.cast_nonneg m)
    _ = _ := by rw [← mul_sum, coefficient_energy f]; ring

/-- Uniform A,B,C, with zero contribution from non-generating pairs. -/
theorem window_variance (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (hT : 0 < T) :
    (∑ B, ∑ C, ∑ A, if Good B C then ‖window f T j₀ k₀ A B C - avg f‖^2 else 0) /
      (m : ℝ)^3 ≤ 3 / (T : ℝ)^2 * ((∑ x, ‖f x‖^2) / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  rw [div_le_iff₀ (by positivity : 0 < (m : ℝ)^3)]
  refine (window_sum_le f T j₀ k₀ hT).trans_eq ?_
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  field_simp

end Unity.ProgressionVariance
