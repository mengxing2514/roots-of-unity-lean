module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The cost of each exceptional occurrence at the second cutoff
-/

@[expose] public section
noncomputable section
namespace Unity.RoughExceptions
open Real

def delta (N : ℕ) : ℝ :=
  Real.log (4*(N : ℝ)) /
    ((Real.log (4*(N : ℝ))^8 - 1) * Real.log (Real.log (4*(N : ℝ))^8 - 1))

private theorem log_two_lower : 1/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem log_lower {N : ℕ} (hN : 2 ≤ N) : 3/2 ≤ Real.log (4 * (N : ℝ)) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^3)
    (by linarith : (2 : ℝ)^3 ≤ 4 * N)
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h,log_two_lower]

private theorem den_bound {L : ℝ} (hL : 3/2 ≤ L) :
    L^8 ≤ 4 * ((L^8-1) * Real.log (L^8-1)) := by
  have hpow : 4 ≤ L^8 :=
    le_trans (by norm_num : (4 : ℝ) ≤ (3/2 : ℝ)^8)
      (pow_le_pow_left₀ (by norm_num) hL 8)
  have hl : 1/2 ≤ Real.log (L^8-1) :=
    log_two_lower.trans (Real.log_le_log (by norm_num) (by linarith))
  linarith only [hpow,mul_le_mul_of_nonneg_left hl (show 0 ≤ L^8-1 by linarith)]

private theorem den_pos {L : ℝ} (hL : 3/2 ≤ L) :
    0 < (L^8-1) * Real.log (L^8-1) := by
  have hpos : 0 < L^8 := pow_pos (by linarith) _
  linarith only [hpos,den_bound hL]

theorem delta_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ delta N := by
  have hl := log_lower hN
  exact div_nonneg (by linarith) (den_pos hl).le

theorem cost {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    (hlog : Real.log (d : ℝ) ≤ Real.log 4 * Real.log (4*(N : ℝ))^4) :
    delta N * Real.log ((N : ℝ)*d + 1) ≤ 16 := by
  let L := Real.log (4 * (N : ℝ))
  have hl : 3/2 ≤ L := log_lower hN
  have hl₁ : 1 ≤ L := by linarith
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd : 1 ≤ (N : ℝ) * d := by
    exact_mod_cast (show 1 ≤ N * d from Nat.mul_pos (by omega) hd)
  have hlog' : Real.log ((N : ℝ)*d + 1) ≤ 4*L^4 := by
    calc
      _ ≤ Real.log (4 * (N : ℝ) * d) := Real.log_le_log (by positivity) (by linarith)
      _ = L + Real.log d := Real.log_mul (by positivity) hp.ne'
      _ ≤ L + Real.log 4 * L^4 := add_le_add_right hlog _
      _ ≤ 4*L^4 := by
        have h₄ : Real.log 4 ≤ 3 := by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hL4 : L ≤ L^4 := by simpa using pow_le_pow_right₀ hl₁ (by decide : 1 ≤ 4)
        linarith only [hL4,mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ L^4)]
  refine (mul_le_mul_of_nonneg_left hlog' (delta_nonneg hN)).trans ?_
  change L / ((L^8-1)*Real.log (L^8-1)) * (4*L^4) ≤ 16
  rw [div_mul_eq_mul_div, div_le_iff₀ (den_pos hl)]
  linarith only [den_bound hl,pow_le_pow_right₀ hl₁ (by decide : 5 ≤ 8)]

theorem word_bound {N d k : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    (hlog : Real.log (d : ℝ) ≤ Real.log 4 * Real.log (4*(N : ℝ))^4)
    (hk : (k : ℝ) ≤ delta N * N) :
    ((N : ℝ)*d + 1)^k ≤ Real.exp 16 ^ N := by
  have hp : 0 < (N : ℝ)*d + 1 := by positivity
  have hl : 0 ≤ Real.log ((N : ℝ)*d + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (pow_pos hp k),Real.log_pow]
  have he := mul_le_mul_of_nonneg_left (cost hN hd hlog) (Nat.cast_nonneg N : (0 : ℝ) ≤ _)
  linarith only [he,mul_le_mul_of_nonneg_right hk hl]

end Unity.RoughExceptions
end
