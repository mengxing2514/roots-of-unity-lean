module

public import UnityRelations.LeafTuplesDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The losses in the dimension and in the proportion of retained samples. -/

@[expose] public section
noncomputable section
namespace Unity.LeafTuples
open Real

theorem log_bound {r m N k : ℕ} {D B C ρ : ℝ}
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hC : 0 ≤ C) (hB : 1 ≤ B) (hρ : 1 ≤ ρ) (hN : 0 < N)
    (hdim : (k : ℝ) ≤ LeafEnergy.C * ((D + 2 * C * m) / r + 1))
    (hcount : exp (-(LeafEnergy.C * ((D + 2 * C * m) / r + 1))) * N ≤
      B ^ (k + 1 + 2 * m) * ρ ^ m) :
    log (N : ℝ) ≤ m * log ρ + K B C * (m + D / r + 1) := by
  let J := LeafEnergy.C * (1 + 2 * C)
  let T := (m : ℝ) + D / r + 1
  let A := LeafEnergy.C * ((D + 2 * C * m) / r + 1)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiv : 0 ≤ D / (r : ℝ) := by positivity
  have hL : A ≤ J * T := by
    unfold J A T
    rw [mul_assoc LeafEnergy.C]
    refine mul_le_mul_of_nonneg_left ?_ LeafEnergy.C_pos.le
    rw [add_div]
    have hle := div_le_self (show 0 ≤ 2 * C * (m : ℝ) by positivity) hr'
    linarith only [hle, hC, mul_nonneg hC hdiv, Nat.cast_nonneg (α := ℝ) m]
  have hsize : (k : ℝ) + 1 + 2 * m ≤ (J + 2) * T := by
    have ht : 1 + 2 * (m : ℝ) ≤ 2 * T := by unfold T; linarith only [hdiv]
    rw [add_mul, add_assoc]
    exact add_le_add (hdim.trans hL) ht
  have hlogs : log (exp (-A) * N) ≤ log (B ^ (k + 1 + 2 * m) * ρ ^ m) :=
    Real.log_le_log (by positivity) hcount
  rw [Real.log_mul (Real.exp_pos _).ne' hN'.ne', Real.log_exp,
    Real.log_mul (pow_ne_zero _ hB'.ne') (pow_ne_zero _ hρ'.ne'),
    Real.log_pow, Real.log_pow] at hlogs
  push_cast at hlogs
  change log (N : ℝ) ≤ m * log ρ + (J + (J + 2) * log B) * T
  linarith only [hlogs, hL, mul_le_mul_of_nonneg_right hsize (Real.log_nonneg hB)]

end Unity.LeafTuples
end
