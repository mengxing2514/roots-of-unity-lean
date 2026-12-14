import UniformCount.TallyAssembly
import UniformCount.RootTransfer

/-!
# Quantifiers of the counting problem

Only positive samples of orders divisible by the tuple length are needed.
The existence of the experiments remains an explicit hypothesis.
-/

noncomputable section
namespace UniformCount.Tally

open scoped Classical

/-- The finite experiment still to be constructed for each positive sample.
The collision factor and the starting level are fixed before the tuple
length, coefficients and common order are specified. -/
def HasExperiments (t : ℕ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ a : Fin (n+1) → ℂ, (∀ i, a i ≠ 0) →
    ∀ m : ℕ, ∀ [NeZero m], n + 1 ∣ m → 0 < Fintype.card (RootSolution a m) →
      Nonempty (Experiment (n+1) m (Fintype.card (RootSolution a m)) t Q)

/-- The original assertion for a specified natural number C. -/
def UniformBound (C : ℕ) : Prop :=
  ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ a : Fin k → ℂ, (∀ i, a i ≠ 0) →
    (solutionsOfSize hk a).Finite ∧
      (solutionsOfSize hk a).ncard ≤ k.factorial * C ^ k

private theorem transfer_experiments {t C : ℕ} {Q : ℝ} (he : HasExperiments t Q)
    (hb : ∀ {k m M : ℕ}, Experiment k m M t Q → 0 < k → M ≤ k.factorial * C^k) :
    UniformBound C := by
  intro k hk a ha
  cases k with
  | zero => omega
  | succ n =>
    apply solutionSet_bound_multiples a ((n+1).factorial * C^(n+1)) (n+1) (Nat.succ_pos n)
    intro m inst hm
    by_cases hp : 0 < Fintype.card (RootSolution a m)
    · obtain ⟨E⟩ := he n (by omega) a ha m hm hp
      exact hb E (Nat.succ_pos n)
    · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)

/-- The conditional uniform count for a fixed starting level. -/
theorem uniform_of_experiments {t : ℕ} {Q : ℝ} (ht : 1 ≤ t)
    (hQ : Q ≤ (2 : ℝ)^t) (he : HasExperiments t Q) :
    UniformBound (2 ^ (1000000 + 3*t)) := by
  apply transfer_experiments he
  intro k m M E hk
  rw [← pow_mul]
  exact E.bound hk ht hQ

/-- Original numerical specialization. -/
theorem uniform_of_experiments26 {Q : ℝ} (hQ : Q ≤ (2 : ℝ)^26)
    (he : HasExperiments 26 Q) : UniformBound (2 ^ 1000000) := by
  apply transfer_experiments he
  intro k m M E hk
  rw [← pow_mul]
  exact E.bound26 hk hQ

/-- A single finite collision constant suffices. -/
theorem exists_uniform_of_experiments {Q : ℝ}
    (he : ∀ t : ℕ, 1 ≤ t → Q ≤ (2 : ℝ)^t → HasExperiments t Q) :
    ∃ C : ℕ, 0 < C ∧ UniformBound C := by
  obtain ⟨t, ht, hQ⟩ := exists_start Q
  exact ⟨2 ^ (1000000 + 3*t), by positivity, uniform_of_experiments ht hQ (he t ht hQ)⟩

/-- Dropping finitely many levels only weakens the experiment requirement. -/
theorem HasExperiments.later {t t' : ℕ} {Q : ℝ} (he : HasExperiments t Q) (htt' : t ≤ t') :
    HasExperiments t' Q := by
  intro n hn a ha m inst hm hp
  obtain ⟨E⟩ := he n hn a ha m hm hp
  exact ⟨{ E with level := fun j hj hjJ => E.level j (htt'.trans hj) hjJ }⟩

/-- One fixed starting level and one fixed collision constant suffice, even
if the starting level is too early for the geometric tail estimate. -/
theorem exists_uniform_of_fixed {t : ℕ} {Q : ℝ} (he : HasExperiments t Q) :
    ∃ C : ℕ, 0 < C ∧ UniformBound C := by
  obtain ⟨r, hr, hQ⟩ := exists_start Q
  have hm : 1 ≤ max t r := hr.trans (le_max_right _ _)
  have hQ' : Q ≤ (2 : ℝ)^(max t r) :=
    hQ.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  exact ⟨2 ^ (1000000 + 3 * max t r), by positivity,
    uniform_of_experiments hm hQ' (he.later (le_max_left _ _))⟩

end UniformCount.Tally
