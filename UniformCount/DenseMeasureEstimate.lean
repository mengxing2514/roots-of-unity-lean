import UniformCount.DenseMeasureDecode

/-!
A bound for arbitrary entropy cost per unit of the root mean square.
This is stated before choosing the numerical constant used for integers.
-/

noncomputable section
namespace UniformCount.Dense
open Finset
open scoped Classical

variable {ι A : Type} [Fintype ι]

theorem roundedRead_rms_le (b : ι → ℝ) :
    Real.sqrt (mean univ (fun x => (roundedRead b x : ℝ)^2)) ≤ length b := by
  have hp : 0 ≤ length b := Real.sqrt_nonneg _
  exact (Real.sqrt_le_sqrt (roundedRead_second_moment b)).trans_eq (Real.sqrt_sq hp)

theorem entropy_deficit_of_integer_bound [Fintype A] (v : ι → ℂ) (b : A → ι → ℝ)
    (h : Separates v b) {c : ℝ} (hc : 0 ≤ c)
    (hprice : ∀ r : (ι → Bool) → ℤ,
      ent univ r ≤ c * Real.sqrt (mean univ (fun x => (r x : ℝ)^2))) :
    (Fintype.card ι : ℝ) - ent univ (evalBits v) ≤ c * ∑ a, length (b a) := by
  have hu : (∑ a, ent univ (roundedRead (b a))) ≤ c * ∑ a, length (b a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (hprice _).trans
      (mul_le_mul_of_nonneg_left (roundedRead_rms_le _) hc)
  exact (sub_le_iff_le_add'.mpr (bits_le_sum_entropy_add_records v b h)).trans hu

end UniformCount.Dense
