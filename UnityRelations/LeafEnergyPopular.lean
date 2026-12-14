module

public import UnityRelations.LeafEnergyPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Popular sums give a dense graph on the sample indices. -/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset
open scoped Classical

variable {α V : Type*} [Fintype α] [AddCommGroup V]

def neighbours (x : α → V) (T : Finset V) (i : α) : Finset α :=
  univ.filter fun j => x i + x j ∈ T

theorem neighbours_symm (x : α → V) (T : Finset V) (i j : α) :
    i ∈ neighbours x T j ↔ j ∈ neighbours x T i := by
  simp [neighbours, add_comm]

theorem edges_eq (x : α → V) (T : Finset V) :
    ∑ z ∈ T, hits (two x) z = ∑ i, ((neighbours x T i).card : ℝ) := by
  rw [sum_hits, card_filter, Fintype.sum_prod_type]
  simp only [neighbours, card_filter, two, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : x i + x j ∈ T <;> simp [h]

theorem popular [Nonempty α] (x : α → V) {k : ℝ} (hk : 16 ≤ k)
    (hc : 16 * (Fintype.card α : ℝ)^2 * pairs x ≤ k * pairs (two x)) :
    ∃ T : Finset V, (T.card : ℝ) ≤ k * (Fintype.card α : ℝ)^2 / pairs x ∧
      (Fintype.card α : ℝ)^2 / k ≤ ∑ i, ((neighbours x T i).card : ℝ) := by
  let n : ℝ := Fintype.card α
  let e : ℝ := pairs x
  let m := hits (two x)
  let U := univ.image (two x)
  let T := U.filter fun z => e ≤ k * m z
  have he : 0 < e := pairs_pos x
  have hk0 : 0 < k := by linarith
  have hm (s : Finset V) : ∑ z ∈ s, m z ≤ n^2 := by
    simpa [n, sq] using sum_hits_le (two x) s
  refine ⟨T, ?_, ?_⟩
  · apply (le_div_iff₀ he).mpr
    calc
      _ = ∑ _z ∈ T, e := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ T, k * m z := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hm _) hk0.le
  have hu : k * pairs (two x) ≤ e * n^2 + k * e * ∑ z ∈ T, m z := by
    calc
      _ = ∑ z ∈ U, k * m z ^ 2 := by rw [← mul_sum, pairs_eq_sum_sq]
      _ ≤ ∑ z ∈ U, (e * m z + if e ≤ k * m z then k * e * m z else 0) := by
        apply sum_le_sum
        intro z _
        have hz : 0 ≤ m z := hits_nonneg _ _
        split
        · have hle : m z ≤ e := hits_two_le x z
          have hle' := mul_le_mul_of_nonneg_left hle (mul_nonneg hk0.le hz)
          nlinarith [mul_nonneg he.le hz]
        · rename_i h
          nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) hz]
      _ = e * (∑ z ∈ U, m z) + k * e * ∑ z ∈ T, m z := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hm U) he.le) le_rfl
  rw [← edges_eq]
  apply (div_le_iff₀ hk0).mpr
  apply le_of_mul_le_mul_left _ he
  change e * n^2 ≤ e * ((∑ z ∈ T, m z) * k)
  change 16 * n^2 * e ≤ k * pairs (two x) at hc
  nlinarith [mul_nonneg he.le (sq_nonneg n)]

end Unity.LeafEnergy
end
