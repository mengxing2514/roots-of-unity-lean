import UniformCount.Tally
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The binary reference distribution used for both masks at level j. -/

noncomputable section
namespace UniformCount.Tally

open Real

lemma maskProb_lt_one (j : ℕ) : maskProb j < 1 := by
  linarith only [maskProb_le j]

lemma mask_price_one (j : ℕ) : -logb 2 (maskProb j) = 4 + η * j := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold maskProb logb
  rw [log_rpow (by norm_num)]
  field_simp
  ring

/-- The cost of a zero under a biased binary reference distribution. -/
lemma price_zero {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 16) :
    -logb 2 (1-p) ≤ 2 * p := by
  have hs : 0 < 1-p := by linarith only [hp']
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at hlog
  have hr : (1-p)⁻¹ - 1 ≤ (4 / 3) * p := by
    rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hs]
    linarith only [hp, mul_nonneg hp (sub_nonneg.mpr hp')]
  have hl : (2 : ℝ) / 3 ≤ log 2 := by linarith only [log_two_gt_d9]
  unfold logb
  rw [← neg_div, div_le_iff₀ (log_pos (by norm_num))]
  linarith only [hlog, hr, mul_le_mul_of_nonneg_left hl hp]

lemma mask_price_zero (j : ℕ) : -logb 2 (1 - maskProb j) ≤ 2 * maskProb j :=
  price_zero (maskProb_pos j).le (maskProb_le j)

/-- A mask of length n ≤ d with expected number of ones u.  The variables
n and u may also denote conditional expectations of the length and count. -/
theorem mask_cross_entropy (j : ℕ) {n d u : ℝ} (hu : 0 ≤ u) (hun : u ≤ n) (hnd : n ≤ d) :
    -u * logb 2 (maskProb j) - (n-u) * logb 2 (1 - maskProb j) ≤
      (4 + η * j) * u + 2 * d * maskProb j := by
  have hzero := mul_le_mul_of_nonneg_right (mask_price_zero j) (sub_nonneg.mpr hun)
  have hdu : n-u ≤ d := by linarith only [hu, hnd]
  have hbound := mul_le_mul_of_nonneg_right hdu (maskProb_pos j).le
  linarith only [hzero, hbound, congrArg (fun x : ℝ => u * x) (mask_price_one j)]

/-- Combine the two cross entropy bounds with the per-level charges for the
quotient and representative bits. -/
theorem mask_step {j : ℕ} {Q d h k e n₁ n₂ u₁ u₂ : ℝ}
    (h₁ : 0 ≤ u₁) (h₁n : u₁ ≤ n₁) (hn₁ : n₁ ≤ d)
    (h₂ : 0 ≤ u₂) (h₂n : u₂ ≤ n₂) (hn₂ : n₂ ≤ d)
    (hm₁ : u₁ ≤ 7600 * e)
    (hm₂ : u₂ ≤ 3300 * k + Q / (2 : ℝ)^j * d)
    (hcode : d * h ≤ 180 * k + u₁ +
      (-u₁ * logb 2 (maskProb j) - (n₁-u₁) * logb 2 (1 - maskProb j)) +
      (-u₂ * logb 2 (maskProb j) - (n₂-u₂) * logb 2 (1 - maskProb j))) :
    d * h ≤ 180 * k + 7600 * e +
      (4 + η * j) * (7600 * e + 3300 * k + Q / (2 : ℝ)^j * d) + 4 * maskProb j * d := by
  have hcoef : 0 ≤ 4 + η * j := by unfold η; positivity
  linarith only [hcode, hm₁, mask_cross_entropy j h₁ h₁n hn₁, mask_cross_entropy j h₂ h₂n hn₂,
    mul_le_mul_of_nonneg_left (add_le_add hm₁ hm₂) hcoef]

end UniformCount.Tally
