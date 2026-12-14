module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
open scoped BigOperators
open Finset
namespace QL.RoughRankSeries

/-- Integer squared-length shells indexed by j ≥ 1 under a binomial count
admit a dimension-linear logarithmic estimate, via a generating function. -/
theorem shell_majorant (n D N : ℕ) (hD : 0 < D) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    1 + 2 * (∑ j ∈ Icc (1 : ℕ) N,
        (((n + D * j).choose n : ℕ) : ℝ) * q ^ (D * j))
      ≤ (1 / (1 - q) ^ (n + 1)) ^ 2 := by
  let f (k : ℕ) : ℝ := (((k + n).choose n : ℕ) : ℝ) * q ^ k
  let s := (Icc (1 : ℕ) N).image (D * ·)
  have hs : Summable f :=
    (hasSum_choose_mul_geometric_of_norm_lt_one n (by simpa [Real.norm_eq_abs, abs_of_nonneg hq₀] using hq₁)).summable
  have hsum : (∑' k, f k) = 1 / (1 - q) ^ (n + 1) :=
    tsum_choose_mul_geometric_of_norm_lt_one n (by simpa [Real.norm_eq_abs, abs_of_nonneg hq₀] using hq₁)
  have hs₀ : 0 ∉ s := by
    simp only [s, mem_image, mem_Icc, not_exists, not_and]
    intro j hj h
    exact (Nat.ne_of_gt (Nat.mul_pos hD (lt_of_lt_of_le Nat.zero_lt_one hj.1))) h
  have he : (∑ j ∈ Icc (1 : ℕ) N,
      (((n + D * j).choose n : ℕ) : ℝ) * q ^ (D * j)) = ∑ k ∈ s, f k := by
    unfold s
    rw [Finset.sum_image]
    · apply sum_congr rfl
      intro j hj
      simp [f, add_comm]
    · intro i hi j hj hij
      exact Nat.eq_of_mul_eq_mul_left hD hij
  have hbound := hs.sum_le_tsum (insert 0 s) (fun k _ => show 0 ≤ f k by dsimp [f]; positivity)
  rw [sum_insert hs₀, hsum, show f 0 = 1 by simp [f]] at hbound
  rw [he]
  nlinarith [sq_nonneg ((1 / (1 - q) ^ (n + 1)) - 1)]

/-- Convert the generating function bound into an exponential bound with
rank-linear logarithm and a factor q. -/
theorem shell_exp_majorant {n : ℕ} (hn : 1 ≤ n) {q q₀ mass : ℝ}
    (hq : 0 ≤ q) (hqq₀ : q ≤ q₀) (hq₀ : q₀ < 1)
    (hm : mass ≤ (1 / (1 - q) ^ (n + 1)) ^ 2) :
    mass ≤ Real.exp ((4 / (1 - q₀)) * n * q) := by
  have hb : 0 < 1 - q := by linarith
  have hb₀ : 0 < 1 - q₀ := by linarith
  have hqdiv : q / (1 - q) ≤ q / (1 - q₀) := by
    apply div_le_div_of_nonneg_left hq hb₀
    linarith
  have hlog : Real.log (1 / (1 - q)) ≤ q / (1 - q₀) := by
    calc
      _ ≤ 1 / (1 - q) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = q / (1 - q) := by field_simp; ring
      _ ≤ _ := hqdiv
  have hpow : (1 / (1 - q) ^ (n + 1)) ^ 2 =
      Real.exp ((2 * ((n : ℝ) + 1)) * Real.log (1 / (1 - q))) := by
    rw [← one_div_pow, ← pow_mul, ← Real.exp_log (show 0 < 1 / (1 - q) by positivity),
      ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_add]
    push_cast
    simp only [Real.log_exp]
    congr 1
    ring
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply hm.trans
  rw [hpow, Real.exp_le_exp]
  calc
    _ ≤ 2 * ((n : ℝ) + 1) * (q / (1 - q₀)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (4 * (n : ℝ)) * (q / (1 - q₀)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end QL.RoughRankSeries
