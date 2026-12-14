module

public import UnityRelations.RoughRankDensity
public import Mathlib.Tactic.FieldSimp

/-!
# Near independence on large primes

For the selected exponent each prime above y contributes a factor
of one. Comparing the remaining power of the rank with exp gives
the loss in the large prime projection estimate.
-/

@[expose] public section

noncomputable section
namespace Unity.RoughRank
open Finset
open scoped Classical

/-- The exponent used for all subsets of the large prime projection. -/
def exponent (y : ℝ) : ℝ := 1 + 1 / ((y-1) * Real.log (y-1))

theorem denominator_pos {y : ℝ} (hy : 2 < y) : 0 < (y-1) * Real.log (y-1) :=
  mul_pos (by linarith) (Real.log_pos (by linarith))

theorem one_le_exponent {y : ℝ} (hy : 2 < y) : 1 ≤ exponent y :=
  le_add_of_nonneg_right (div_nonneg zero_le_one (denominator_pos hy).le)

theorem factor_of_large {y : ℝ} {p : ℕ} (hy : 2 < y) (hp : y < p) :
    factor (exponent y) p = 1 := by
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : 0 < (p : ℝ)-1 := by linarith
  have h₁ : 1 < y - 1 := by linarith
  have h₂ : y-1 ≤ (p : ℝ)-1 := by linarith
  have hd := denominator_pos hy
  have hlog : Real.log (p : ℝ) - Real.log ((p : ℝ)-1) ≤ 1 / ((p : ℝ)-1) := by
    rw [← Real.log_div hp₀.ne' hp₁.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp₀ hp₁)).trans_eq ?_
    field_simp
    ring
  have hfrac : 1 / ((p : ℝ)-1) ≤ Real.log ((p : ℝ)-1) / ((y-1) * Real.log (y-1)) := by
    rw [div_le_div_iff₀ hp₁ hd,one_mul,mul_comm (Real.log _)]
    exact mul_le_mul h₂ (Real.log_le_log (by linarith) h₂)
      (Real.log_pos h₁).le hp₁.le
  rw [factor, max_eq_left_iff, div_le_one (Real.rpow_pos_of_pos hp₁ _),
    Real.le_rpow_iff_log_le hp₀ hp₁,exponent,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [hlog,hfrac]

theorem density_of_large {m : ℕ} {y : ℝ} {S : Finset ℂ}
    (hy : 2 < y) (hsq : Squarefree m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → y < p) (hr : ∀ z ∈ S, z ^ m = 1) :
    (S.card : ℝ) ≤ (rank S : ℝ) ^ exponent y := by
  have h : correction (exponent y) m = 1 :=
    Finset.prod_eq_one fun p hx => factor_of_large hy
      (hp p (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx))
  simpa only [h,mul_one] using density (one_le_exponent hy) hsq hr

/-- The loss at the chosen ambient size, valid simultaneously on all
subsets of a finite projection of size at most 2n. -/
theorem thin {m n : ℕ} {y : ℝ} {S : Finset ℂ}
    (hy : 2 < y) (hsq : Squarefree m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → y < p) (hr : ∀ z ∈ S, z ^ m = 1)
    (hs : S.card ≤ 2*n) :
    (1 - Real.log (4*(n : ℝ)) / ((y-1)*Real.log (y-1))) * S.card ≤
      (Module.finrank ℚ (Submodule.span ℚ (S : Set ℂ)) : ℝ) := by
  let D := (y-1) * Real.log (y-1)
  let L := Real.log (4*(n : ℝ)) / D
  change (1 - L) * S.card ≤ (rank S : ℝ)
  have hd : 0 < D := denominator_pos hy
  have hpow := density_of_large hy hsq hp hr
  by_cases hz : rank S = 0
  · have he : exponent y ≠ 0 := (zero_lt_one.trans_le (one_le_exponent hy)).ne'
    rw [hz,Nat.cast_zero,Real.zero_rpow he] at hpow
    rw [le_antisymm hpow (Nat.cast_nonneg _),mul_zero]
    exact Nat.cast_nonneg _
  have hpos : 0 < (rank S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hsize : (rank S : ℝ) ≤ 4 * n := by
    exact_mod_cast (show rank S ≤ 4 * n by have := rank_le_card S; omega)
  have hrest : (rank S : ℝ) ^ (1 / D) ≤ Real.exp L := by
    rw [Real.rpow_def_of_pos hpos,Real.exp_le_exp,mul_one_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos hsize) hd.le
  rw [exponent,Real.rpow_add hpos,Real.rpow_one] at hpow
  calc
    _ ≤ Real.exp (-L) * S.card := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp (-L)]) (Nat.cast_nonneg _)
    _ ≤ Real.exp (-L) * ((rank S : ℝ) * Real.exp L) :=
      mul_le_mul_of_nonneg_left (hpow.trans
        (mul_le_mul_of_nonneg_left hrest hpos.le)) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

end Unity.RoughRank
end
