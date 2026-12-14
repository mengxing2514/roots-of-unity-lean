module

public import UnityRelations.HeightUniform

/-!
# Theorem 1.4 of Counting relations and colouring the roots of unity

The constants and the starting length are independent of the positive
integer height. The lower endpoint uses only pairwise distinct roots
and witnesses with final coefficient minus one.
-/

@[expose] public section
noncomputable section
namespace Unity
open Variable Real Filter

theorem theorem_1_4 :
    (∀ H k : ℕ, (Distinct H k).Finite ∧ (Bounded H k).Finite) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ H : ℕ, 1 ≤ H →
      c * min (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ)))) ≤
        (((Distinct H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) ∧
      (((Distinct H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) ≤
        (((Bounded H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) ∧
      (((Bounded H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) ≤
        C * min (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ)))) :=
  ⟨fun H k => ⟨HeightLower.distinct_finite H k, HeightLower.bounded_finite H k⟩,
    HeightResult.combine HeightUniform.height⟩

end Unity
