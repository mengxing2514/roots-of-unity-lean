module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a dyadic cutoff above the support threshold, with a
logarithm controlled uniformly even at height one. -/

@[expose] public section
noncomputable section
namespace Unity.HeightTail

private theorem dyadic (x : ℕ) (hx : 2 ≤ x) :
    ∃ j : ℕ, x ≤ 2^j ∧ 2^j ≤ 2*x := by
  have hex : ∃ j : ℕ, x ≤ 2 ^ j := ⟨x, Nat.lt_two_pow_self.le⟩
  let j := Nat.find hex
  have hlo : x ≤ 2^j := Nat.find_spec hex
  have hpos : 0 < j := by
    by_contra! he
    rw [show j = 0 by omega, pow_zero] at hlo
    omega
  have hprev : 2^(j-1) < x :=
    Nat.lt_of_not_ge (Nat.find_min hex (show j-1 < j by omega))
  refine ⟨j, hlo, ?_⟩
  calc
    2^j = 2^(j-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hpos]
    _ ≤ 2*x := by omega

theorem scale (r₀ C H : ℕ) (hC : 1 ≤ C) (hH : 1 ≤ H) :
    ∃ r ≥ r₀, 2 ≤ 2^r ∧ H ≤ 2^r ∧ (2*H)^C ≤ 2^r ∧
      Real.log (2 * ((2^r : ℕ) : ℝ)) ≤ ((r₀+2+C : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
  have h2 : 2 ≤ 2*H := by omega
  have hc : 2 * H ≤ (2*H)^C := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 2*H by omega) hC
  obtain ⟨j, hj, hj'⟩ := dyadic _ (h2.trans hc)
  let r := r₀+j
  have hr : (2*H)^C ≤ 2^r := hj.trans (Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega))
  refine ⟨r, Nat.le_add_right _ _, h2.trans (hc.trans hr), by omega, hr, ?_⟩
  have hu : 2 * 2^r ≤ (2*H)^(r₀+2+C) := by
    calc
      2 * 2^r = 2 * (2^r₀ * 2^j) := by rw [show r = r₀+j from rfl, pow_add]
      _ ≤ 2 * (2^r₀ * (2*(2*H)^C)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj')
      _ = 2^(r₀+2) * (2*H)^C := by rw [pow_add]; ring
      _ ≤ (2*H)^(r₀+2+C) := by
        rw [pow_add (2*H) (r₀+2) C]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _)
  have hu' : (2 : ℝ) * ((2^r : ℕ) : ℝ) ≤ (2 * (H : ℝ))^(r₀+2+C) := by exact_mod_cast hu
  exact (Real.log_le_log (by positivity) hu').trans_eq (Real.log_pow ..)

end Unity.HeightTail
