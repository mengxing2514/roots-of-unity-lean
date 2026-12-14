import UniformCount.DenseDefs
import UniformCount.MeanCellVariance

/-! A rounded, centred linear statistic on independent fair bits. -/

noncomputable section
namespace UniformCount.Dense
open scoped Classical
open Finset

variable {ι : Type}

def centredBit (u : Bool) : ℝ := if u then 1/2 else -(1/2)

private def flipBit (i : ι) (x : ι → Bool) (j : ι) : Bool :=
  if j = i then !(x j) else x j

private theorem flipBit_twice (i : ι) : Function.Involutive (flipBit i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flipBit, h]

private theorem centredBit_flip (i : ι) (x : ι → Bool) :
    centredBit (flipBit i x i) = -centredBit (x i) := by
  cases hx : x i <;> simp [centredBit, flipBit, hx]

variable [Fintype ι]

/-- Real projection of the bit vector after subtracting its mean. -/
def centredRead (b : ι → ℝ) (x : ι → Bool) : ℝ := ∑ i, centredBit (x i) * b i

/-- Integer record for the projection, rounded to the nearest integer. -/
def roundedRead (b : ι → ℝ) (x : ι → Bool) : ℤ := ⌊centredRead b x + 1/2⌋

private theorem cross_term (b : ι → ℝ) (i j : ι) :
    mean univ (fun x : ι → Bool =>
      (centredBit (x i) * b i) * (centredBit (x j) * b j)) =
      if j = i then b i ^ 2 / 4 else 0 := by
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    refine (mean_congr ?_).trans (mean_const univ_nonempty _)
    intro x _
    cases x i <;> simp only [centredBit, Bool.false_eq_true, ite_false, ite_true] <;> ring
  · rw [ite_eq_right h]
    let f : (ι → Bool) → ℝ := fun x =>
      (centredBit (x i) * b i) * (centredBit (x j) * b j)
    have he := mean_univ_equiv ((flipBit_twice i).toPerm (flipBit i)) f
    have hf : (fun x => f (flipBit i x)) = fun x => -f x := by
      funext x
      have hj : flipBit i x j = x j := ite_eq_right h
      simp only [f, centredBit_flip, hj, neg_mul]
    change mean univ (fun x => f (flipBit i x)) = mean univ f at he
    rw [hf, mean_neg] at he
    change mean univ f = 0
    linarith

/-- The mixed terms cancel by flipping one coordinate. -/
theorem centredRead_second_moment (b : ι → ℝ) :
    mean univ (fun x => centredRead b x ^ 2) = length b ^ 2 / 4 := by
  have hsq : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [length, Real.sq_sqrt hsq]
  simp only [centredRead, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [mean_sum]
  simp_rw [mean_sum]
  simp only [← pow_two, cross_term]
  simp [Finset.sum_div]

/-- Rounding is zero near zero.  A nonzero rounded value is at most
twice the original magnitude. -/
theorem round_sq_le (t : ℝ) : ((⌊t + 1/2⌋ : ℤ) : ℝ)^2 ≤ 4 * t^2 := by
  let z := ⌊t + 1/2⌋
  have hu : (z : ℝ) ≤ t + 1/2 := Int.floor_le _
  have hl : t + 1/2 < (z : ℝ) + 1 := Int.lt_floor_add_one _
  have hb : |(z : ℝ)| ≤ 2 * |t| := by
    apply abs_le.mpr
    constructor
    · by_cases hz : z < 0
      · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
        linarith [neg_le_abs t]
      · have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast (le_of_not_gt hz)
        linarith [abs_nonneg t]
    · by_cases hz : 0 < z
      · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
        linarith [le_abs_self t]
      · have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hz)
        linarith [abs_nonneg t]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow, sq_abs] at hp
  norm_num at hp
  exact hp

theorem roundedRead_second_moment (b : ι → ℝ) :
    mean univ (fun x => (roundedRead b x : ℝ)^2) ≤ length b ^ 2 := by
  have hm : mean univ (fun x => (roundedRead b x : ℝ)^2) ≤
      mean univ (fun x => 4 * centredRead b x ^ 2) :=
    mean_mono fun _ _ => round_sq_le _
  rw [mean_const_mul, centredRead_second_moment] at hm
  linarith

end UniformCount.Dense
