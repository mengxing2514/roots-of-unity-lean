module

public import UnityRelations.RationalUpper
public import UnityRelations.VariableResultsLength
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Combining the two cutoffs for integer coefficients -/

@[expose] public section
noncomputable section
namespace Unity.HeightResult
open Unity.Variable Real Filter

/-- The uniform estimate from the height cutoff, before taking roots. -/
def HeightEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ H : ℕ, 1 ≤ H →
    ((Bounded H N).ncard : ℝ) ≤ ((N-1).factorial : ℝ) *
      (C * log (2 * (H : ℝ)))^(N-1)

private theorem root_le {n : ℕ} {X A : ℝ} (hn : 0 < n) (hX : 0 ≤ X) (hA : 0 ≤ A)
    (h : X ≤ (n.factorial : ℝ) * A ^ n) :
    (X / n.factorial) ^ (1 / (n : ℝ)) ≤ A := by
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : X / n.factorial ≤ A ^ n := (div_le_iff₀ hf).mpr (h.trans_eq (mul_comm _ _))
  rw [one_div]
  exact (rpow_le_rpow (div_nonneg hX hf.le) hd (by positivity)).trans_eq
    (pow_rpow_inv_natCast hA hn.ne')

/-- A common threshold in the length works for every positive integer
height. The lower bound counts distinct roots with last coefficient −1. -/
theorem combine (h : HeightEstimate) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ H : ℕ, 1 ≤ H →
      c * min (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ)))) ≤
        (((Distinct H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) ∧
      (((Distinct H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) ≤
        (((Bounded H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) ∧
      (((Bounded H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) ≤
        C * min (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ)))) := by
  obtain ⟨c, hc, hlower⟩ := HeightLower.lower_distinct
  obtain ⟨A, hA, hheight⟩ := h
  obtain ⟨B, hB, hlength⟩ := VariableResults.height_length RationalUpper.uniform
  have ht : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c, max A B, hc, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hlower, hlength, eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop 1)] with k hl hk hk2 hklog
  intro H hH
  refine ⟨hl H hH, ?_, ?_⟩
  · have hsub := Set.ncard_le_ncard (distinct_subset H k) (HeightLower.bounded_finite H k)
    exact rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (by positivity)) (by positivity)
  · have hn : 0 < k-1 := by omega
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hx : 0 ≤ log (2 * (H : ℝ)) := log_nonneg (by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith)
    have hy : 0 ≤ log (log (3 * (k : ℝ))) :=
      log_nonneg (hklog.trans (log_le_log hk' (by linarith)))
    rcases le_total (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ)))) with hxy | hyx
    · rw [min_eq_left hxy]
      exact (root_le hn (by positivity) (mul_nonneg hA.le hx) (hheight k hk2 H hH)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    · rw [min_eq_right hyx]
      exact (root_le hn (by positivity) (mul_nonneg hB.le hy) (hk H)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)

end Unity.HeightResult
end
