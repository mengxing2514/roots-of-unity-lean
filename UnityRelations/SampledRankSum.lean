module

public import UnityRelations.SampledRankDefs
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite sums with the generating pair condition kept inside the sum. -/
noncomputable section
namespace Unity.SampledRank
open Unity.ProgressionVariance Finset

variable {m : ℕ} [NeZero m]

def goodSum (f : ZMod m → ZMod m → ZMod m → ℝ) : ℝ :=
  ∑ B, ∑ C, ∑ A, if Good B C then f A B C else 0

theorem goodSum_mono {f g : ZMod m → ZMod m → ZMod m → ℝ}
    (h : ∀ A B C, f A B C ≤ g A B C) : goodSum f ≤ goodSum g := by
  refine sum_le_sum fun B _ => sum_le_sum fun C _ => sum_le_sum fun A _ => ?_
  split
  · exact h _ _ _
  · exact le_rfl

theorem goodSum_const_le (m : ℕ) [NeZero m] {c : ℝ} (hc : 0 ≤ c) :
    goodSum (m := m) (fun _ _ _ => c) ≤ (m : ℝ)^3 * c := by
  calc
    _ ≤ ∑ _B : ZMod m, ∑ _C : ZMod m, ∑ _A : ZMod m, c := by
      refine sum_le_sum fun B _ => sum_le_sum fun C _ => sum_le_sum fun A _ => ?_
      split
      · exact le_rfl
      · exact hc
    _ = _ := by simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; ring

theorem goodSum_add (f g : ZMod m → ZMod m → ZMod m → ℝ) :
    goodSum (fun A B C => f A B C + g A B C) = goodSum f + goodSum g := by
  have hi (A B C) : (if Good B C then f A B C + g A B C else 0) =
      (if Good B C then f A B C else 0) + (if Good B C then g A B C else 0) := by
    split <;> simp
  simp only [goodSum,hi,sum_add_distrib]

theorem goodSum_mul (c : ℝ) (f : ZMod m → ZMod m → ZMod m → ℝ) :
    goodSum (fun A B C => c * f A B C) = c * goodSum f := by
  simp only [goodSum,mul_sum,mul_ite,mul_zero]

theorem goodSum_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod m → ZMod m → ZMod m → ℝ) :
    goodSum (fun A B C => ∑ i ∈ s, f i A B C) = ∑ i ∈ s, goodSum (f i) := by
  have hi (A B C) : (if Good B C then ∑ i ∈ s, f i A B C else 0) =
      ∑ i ∈ s, if Good B C then f i A B C else 0 := by
    by_cases h : Good B C <;> simp [h]
  simp only [goodSum,hi]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun C _ => sum_comm

end Unity.SampledRank
end
