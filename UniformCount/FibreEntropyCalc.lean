import UniformCount.FiniteEntropyDefs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Two bounds on binary entropy.  For odds t ≥ 1 and E(t) the unnormalised
entropy in nats, the ratios E(t)(1+t)/t and E(t)^2/t are respectively
increasing and decreasing.  Both signs follow from log x ≤ x - 1.
-/

namespace UniformCount.Fibre
noncomputable section
open Real

private def E (t : ℝ) := (1 + t) * log (1 + t) - t * log t

private theorem deriv_E {t : ℝ} (ht : 0 < t) :
    HasDerivAt E (log (1 + t) - log t) t := by
  have h1 : 0 < 1 + t := by positivity
  have hi := hasDerivAt_id' t
  have hj := hi.const_add 1
  have hd := (hj.mul (hj.log h1.ne')).sub (hi.mul (hi.log ht.ne'))
  convert hd using 1
  · rfl
  · field_simp
    ring

private theorem log_diff_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * (log x - log y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at h'
  linarith

private theorem log_diff_upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub y (x / y), mul_div_cancel₀ _ hy.ne'] at h'
  linarith

private theorem lower_deriv {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun x => E x * (1 + x) / x)
      (((t - 1) * ((1 + t) * (log (1 + t) - log t)) - log t) / t ^ 2) t := by
  have ht' : 0 < t := by linarith
  have hi := hasDerivAt_id' t
  have hd := ((deriv_E ht').mul (hi.const_add 1)).div hi ht'.ne'
  convert hd using 1
  simp only [Pi.mul_apply, E]
  ring

private theorem upper_deriv {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun x => E x ^ 2 / x)
      (E t * ((t - 1) * (log (1 + t) - log t) - log t) / t ^ 2) t := by
  have ht' : 0 < t := by linarith
  have hd := ((deriv_E ht').pow 2).div (hasDerivAt_id' t) ht'.ne'
  convert hd using 1
  simp only [Pi.pow_apply, E]
  ring

private theorem lower_sign {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ ((t - 1) * ((1 + t) * (log (1 + t) - log t)) - log t) / t ^ 2 := by
  have ht' : 0 < t := by linarith
  have hl := log_diff_lower (by positivity : 0 < 1 + t) ht'
  rw [add_sub_cancel_right] at hl
  apply div_nonneg _ (sq_nonneg t)
  exact sub_nonneg.mpr ((log_le_sub_one_of_pos ht').trans
    (le_mul_of_one_le_right (sub_nonneg.mpr ht) hl))

private theorem upper_sign {t : ℝ} (ht : 1 ≤ t) :
    E t * ((t - 1) * (log (1 + t) - log t) - log t) / t ^ 2 ≤ 0 := by
  have ht' : 0 < t := by linarith
  have h1 : 0 < 1 + t := by positivity
  have hE : 0 ≤ E t := by
    have hh := log_diff_lower h1 ht'
    unfold E
    linarith [log_nonneg ht]
  have hl := log_diff_lower ht' (by norm_num : (0 : ℝ) < 1)
  rw [log_one, sub_zero] at hl
  have hu := log_diff_upper h1 ht'
  rw [add_sub_cancel_right] at hu
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
  apply mul_nonpos_of_nonneg_of_nonpos hE
  apply sub_nonpos.mpr
  apply le_of_mul_le_mul_left _ ht'
  rw [mul_left_comm t]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr ht) hu).trans hl

private theorem odds_estimates {t : ℝ} (ht : 1 ≤ t) :
    4 * log 2 * t ≤ E t * (1 + t) ∧ E t ^ 2 ≤ 4 * log 2 ^ 2 * t := by
  have hm : MonotoneOn (fun x => E x * (1 + x) / x) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun x hx => (lower_deriv (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (lower_deriv (Set.mem_Ici.mp (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := Set.mem_Ici.mp (interior_subset hx)
      rw [(lower_deriv hx').deriv]
      exact lower_sign hx'
  have ha : AntitoneOn (fun x => E x ^ 2 / x) (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun x hx => (upper_deriv (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (upper_deriv (Set.mem_Ici.mp (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := Set.mem_Ici.mp (interior_subset hx)
      rw [(upper_deriv hx').deriv]
      exact upper_sign hx'
  have h1 : E 1 = 2 * log 2 := by norm_num [E]
  have hlo := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hhi := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have ht' : 0 < t := by linarith
  simp only [h1, div_one] at hlo hhi
  constructor
  · rw [← le_div_iff₀ ht']
    linarith
  · rw [← div_le_iff₀ ht']
    linarith

/-- Logarithmic weight of a cell of mass x, measured in bits. -/
def weight (x : ℝ) : ℝ := x * log x / log 2

/-- Entropy cost of aggregating two disjoint cells. -/
def cost (x y : ℝ) : ℝ := weight (x + y) - weight x - weight y

theorem logTwo_pos : 0 < log 2 := log_pos (by norm_num)

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]
@[simp] theorem cost_zero (x : ℝ) : cost x 0 = 0 := by simp [cost]

theorem cost_comm (x y : ℝ) : cost x y = cost y x := by
  unfold cost
  rw [add_comm x y]
  ring

private theorem cost_of_odds {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    cost (t * y) y = y * E t / log 2 := by
  unfold cost weight E
  rw [show t * y + y = (1 + t) * y by ring, log_mul (by positivity) hy.ne',
    log_mul ht.ne' hy.ne']
  ring

private theorem ordered_estimates {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    4 * x * y ≤ (x + y) * cost x y ∧ cost x y ^ 2 ≤ 4 * x * y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  let t := x / y
  have ht : 1 ≤ t := (one_le_div hy).mpr hxy
  have ht' : 0 < t := by linarith
  have hxy' : x = t * y := (div_mul_cancel₀ x hy.ne').symm
  obtain ⟨hlo, hhi⟩ := odds_estimates ht
  rw [hxy', cost_of_odds ht' hy]
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ logTwo_pos]
    linarith only [mul_le_mul_of_nonneg_right hlo (sq_nonneg y)]
  · rw [div_pow, div_le_iff₀ (pow_pos logTwo_pos 2)]
    linarith only [mul_le_mul_of_nonneg_right hhi (sq_nonneg y)]

/-- At x + y = 1 this says 4xy ≤ h(x) ≤ 2√(xy), with the upper
inequality squared.  Arbitrary nonnegative cell masses are allowed. -/
theorem cost_estimates {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 * x * y ≤ (x + y) * cost x y ∧ cost x y ^ 2 ≤ 4 * x * y := by
  rcases le_total y x with h | h
  · exact ordered_estimates hy h
  · rw [cost_comm, add_comm x y, mul_right_comm 4 x y]
    exact ordered_estimates hx h


theorem cost_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cost x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hy' : y = 0 := by linarith
    rw [hy', cost_zero]
  · apply nonneg_of_mul_nonneg_right _ h
    exact le_trans (by positivity) (cost_estimates hx hy).1

theorem cost_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cost x y ≤ x + y := by
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  linarith only [(cost_estimates hx hy).2, sq_nonneg (x - y)]

theorem cost_self {x : ℝ} (hx : 0 ≤ x) : cost x x = 2 * x := by
  apply le_antisymm
  · linarith only [cost_le hx hx]
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · apply le_of_mul_le_mul_left _ (show 0 < x + x by positivity)
    linarith only [(cost_estimates hx.le hx.le).1]

theorem weight_mul (x y : ℝ) : weight (x * y) = x * weight y + y * weight x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  unfold weight
  rw [log_mul hx hy]
  ring

theorem cost_scale (x y z : ℝ) : cost (x * z) (y * z) = z * cost x y := by
  unfold cost
  rw [← add_mul, weight_mul, weight_mul, weight_mul]
  ring

/-- Only the two mixed outcomes coalesce when the integer sum is recorded. -/
theorem loss_bound {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    4 * cost (a * d) (b * c) ≤ (c + d) * cost a b + (a + b) * cost c d := by
  have h₁ := (cost_estimates ha hb).1
  have h₂ := (cost_estimates hc hd).1
  have h₃ := (cost_estimates (mul_nonneg ha hd) (mul_nonneg hb hc)).2
  have h₄ := mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁)
  have h₅ := sq_nonneg ((c + d) * cost a b - (a + b) * cost c d)
  apply le_of_sq_le_sq _
    (add_nonneg (mul_nonneg (add_nonneg hc hd) (cost_nonneg ha hb))
      (mul_nonneg (add_nonneg ha hb) (cost_nonneg hc hd)))
  linarith only [h₃, h₄, h₅]

/-- Total entropy in bits, multiplied by the size of the product space. -/
theorem mixed_identity (a b c d : ℝ) :
    weight ((a + b) * (c + d)) - (weight (a * c) +
      weight (a * d + b * c) + weight (b * d)) =
      (c + d) * cost a b + (a + b) * cost c d - cost (a * d) (b * c) := by
  unfold cost
  simp only [weight_mul]
  ring

end
end UniformCount.Fibre
