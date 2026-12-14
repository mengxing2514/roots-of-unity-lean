import UniformCount.DenseMeasureEstimate
import UniformCount.DenseInteger

/-! The entropy lost by observing only the complex binary sum. -/

noncomputable section
namespace UniformCount.Dense
open Finset
open scoped Classical

theorem entropy_deficit_eight {ι A : Type} [Fintype ι] [Fintype A]
    (v : ι → ℂ) (b : A → ι → ℝ) (h : Separates v b) :
    (Fintype.card ι : ℝ) - ent univ (evalBits v) ≤ 8 * ∑ a, length (b a) :=
  entropy_deficit_of_integer_bound v b h (by norm_num) (integer_entropy_eight univ)

theorem entropy_deficit {ι A : Type} [Fintype ι] [Fintype A]
    (v : ι → ℂ) (b : A → ι → ℝ) (h : Separates v b) :
    (Fintype.card ι : ℝ) - ent univ (evalBits v) ≤ 512 * ∑ a, length (b a) :=
  entropy_deficit_of_integer_bound v b h (by norm_num) (integer_entropy univ)

theorem large_entropy_of_sixteenth {ι A : Type} [Fintype ι] [Fintype A]
    (v : ι → ℂ) (b : A → ι → ℝ) (h : Separates v b)
    (hc : (∑ a, length (b a)) ≤ (Fintype.card ι : ℝ) / 16) :
    (Fintype.card ι : ℝ) / 2 ≤ ent univ (evalBits v) := by
  linarith only [entropy_deficit_eight v b h, hc]

/-- A separating family of total length at most n/1024 preserves at least
half of the n bits of information in the complex subset sum. -/
theorem large_entropy {ι A : Type} [Fintype ι] [Fintype A]
    (v : ι → ℂ) (b : A → ι → ℝ) (h : Separates v b)
    (hc : (∑ a, length (b a)) ≤ (Fintype.card ι : ℝ) / 1024) :
    (Fintype.card ι : ℝ) / 2 ≤ ent Finset.univ (evalBits v) := by
  linarith only [entropy_deficit v b h, hc]

end UniformCount.Dense
