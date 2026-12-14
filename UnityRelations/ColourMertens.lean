module

public import UnityRelations.Boundary
public import UnityRelations.Vendor.PNT.Mertens
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! The two unconditional estimates on prime prefixes used by the colouring proof. -/

namespace Unity.ColourMertens

open Finset Real
noncomputable section

private theorem primeFilter (n : ℕ) :
    Boundary.primesTo n = (Ioc 0 n).filter Nat.Prime := by
  ext p
  rw [Boundary.mem_primesTo, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.pos, hle⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hle, hp⟩

private theorem abs_exp_sub_le (u : ℝ) :
    |exp u - 1| ≤ |u| * exp |u| := by
  by_cases hu : 0 ≤ u
  · have he : 1 ≤ exp u := by simpa only [exp_zero] using exp_le_exp.mpr hu
    have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hm
    rw [abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [hm]
  · have hu' : u ≤ 0 := (lt_of_not_ge hu).le
    have he : exp u ≤ 1 := by simpa only [exp_zero] using exp_le_exp.mpr hu'
    have he' : 1 ≤ exp (-u) := by
      simpa only [exp_zero] using exp_le_exp.mpr (neg_nonneg.mpr hu')
    rw [abs_of_nonpos hu', abs_of_nonpos (sub_nonpos.mpr he)]
    calc
      - (exp u - 1) ≤ -u := by linarith only [add_one_le_exp u]
      _ ≤ -u * exp (-u) := le_mul_of_one_le_right (neg_nonneg.mpr hu') he'

private theorem euler_formula {n : ℕ} (hn : 2 ≤ n) :
    Boundary.euler (Boundary.primesTo n) =
      exp eulerMascheroniConstant * log n * exp (-Mertens.E₃ n) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := Mertens.prod_one_minus_div_prime_eq hn'
  rw [Nat.floor_natCast] at hp
  unfold Boundary.euler
  simp only [one_div] at hp
  rw [Finset.prod_inv_distrib, primeFilter, hp, exp_neg, exp_neg]
  field_simp

/-- Mertens' third theorem in the absolute-error form required by the
prime-prefix determinant and palette estimates. -/
theorem euler_prefix_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |Boundary.euler (Boundary.primesTo n) -
          exp eulerMascheroniConstant * log n| ≤ C := by
  obtain ⟨c, hc⟩ := Mertens.E₃.abs_le
  let a : ℝ := max c 0
  have ha : 0 ≤ a := le_max_right _ _
  have hac : c ≤ a := le_max_left _ _
  refine ⟨exp eulerMascheroniConstant * (a * exp (a / log 2)), by positivity, ?_⟩
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log (n : ℝ) := log_pos (by linarith)
  have hl2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hlog : log (2 : ℝ) ≤ log (n : ℝ) := log_le_log two_pos hn'
  have hE : |(-Mertens.E₃ (n : ℝ))| ≤ a / log n := by
    rw [abs_neg]
    exact (hc _ hn').trans (div_le_div_of_nonneg_right hac hl.le)
  have hExp : exp |(-Mertens.E₃ (n : ℝ))| ≤ exp (a / log 2) :=
    exp_le_exp.mpr (hE.trans (div_le_div_of_nonneg_left ha hl2 hlog))
  rw [euler_formula hn, ← mul_sub_one, abs_mul,
    abs_of_nonneg (mul_nonneg (exp_pos _).le hl.le)]
  calc
    _ ≤ (exp eulerMascheroniConstant * log n) *
        (|(-Mertens.E₃ (n : ℝ))| * exp |(-Mertens.E₃ (n : ℝ))|) :=
      mul_le_mul_of_nonneg_left (abs_exp_sub_le _) (by positivity)
    _ ≤ (exp eulerMascheroniConstant * log n) *
        ((a / log n) * exp (a / log 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hE hExp (exp_pos _).le (div_nonneg ha hl.le)) (by positivity)
    _ = _ := by field_simp

theorem euler_prefix_bound_scaled :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |Boundary.euler (Boundary.primesTo n) -
          exp eulerMascheroniConstant * log n| ≤ exp eulerMascheroniConstant * C := by
  obtain ⟨C, hc, h⟩ := euler_prefix_bound
  refine ⟨C / exp eulerMascheroniConstant, by positivity, fun n hn => ?_⟩
  have h' : exp eulerMascheroniConstant * (C / exp eulerMascheroniConstant) = C := by
    field_simp
  rw [h']
  exact h n hn

private def correction (p : ℕ) : ℝ :=
  if 2 ≤ p then log (p : ℝ) / (((p : ℝ) - 1) * p) else 0

private theorem correction_nonneg (p : ℕ) : 0 ≤ correction p := by
  by_cases hp : 2 ≤ p
  · have hc : (2 : ℝ) ≤ p := by exact_mod_cast hp
    simp only [correction, ite_eq_left hp]
    exact div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  · simp [correction, hp]

private theorem correction_le_rpow (p : ℕ) :
    correction p ≤ 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  by_cases hp : 2 ≤ p
  · have hc : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hc0 : (0 : ℝ) < p := by linarith
    have hlog : log (p : ℝ) ≤ 2 * sqrt p := by
      have hh := log_le_sub_one_of_pos (sqrt_pos_of_pos hc0)
      rw [log_sqrt hc0.le] at hh
      linarith
    rw [correction, ite_eq_left hp]
    calc
      _ ≤ 2 * sqrt (p : ℝ) / (((p : ℝ) - 1) * p) :=
        div_le_div_of_nonneg_right hlog (mul_nonneg (by linarith) hc0.le)
      _ ≤ 2 * sqrt (p : ℝ) / ((p : ℝ) ^ 2 / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith [mul_nonneg hc0.le (show 0 ≤ (p : ℝ) - 2 by linarith)]
      _ = 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
        calc
          _ = 4 * (sqrt (p : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by field_simp; ring
          _ = _ := by
            rw [sqrt_eq_rpow, show (p : ℝ) ^ (2 : ℕ) = (p : ℝ) ^ (2 : ℝ) by simp,
              ← rpow_sub hc0]
            norm_num
  · simp [correction, hp, Real.rpow_nonneg (Nat.cast_nonneg p)]

private theorem correction_summable : Summable correction :=
  Summable.of_nonneg_of_le correction_nonneg correction_le_rpow
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2) : ℝ) < -1)).mul_left 4)

/-- Replacing p by p-1 in the denominator of Mertens' first theorem costs
only a bounded additive error. This is the determinant term in the lower bound. -/
theorem log_prime_weight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |∑ p ∈ Boundary.primesTo n, log (p : ℝ) / ((p : ℝ) - 1) - log n| ≤ C := by
  let C₀ := ∑' p, correction p
  have hc0 : 0 ≤ C₀ := tsum_nonneg correction_nonneg
  refine ⟨log 4 + 4 + C₀, by positivity, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := Mertens.sum_log_prime_div_eq_log hn'
  rw [Nat.floor_natCast, ← primeFilter] at hp
  have he : (∑ p ∈ Boundary.primesTo n, log (p : ℝ) / ((p : ℝ) - 1)) =
      (∑ p ∈ Boundary.primesTo n, log (p : ℝ) / p) +
        ∑ p ∈ Boundary.primesTo n, correction p := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have h2 := (Boundary.mem_primesTo.mp hp).2.two_le
    have h2' : (2 : ℝ) ≤ p := by exact_mod_cast h2
    simp only [correction, ite_eq_left h2]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [he, add_sub_right_comm]
  calc
    _ ≤ |(∑ p ∈ Boundary.primesTo n, log (p : ℝ) / p) - log n| +
          |∑ p ∈ Boundary.primesTo n, correction p| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (sum_nonneg fun p _ => correction_nonneg p)]
      exact add_le_add hp (correction_summable.sum_le_tsum _ fun p _ => correction_nonneg p)

end
end Unity.ColourMertens
