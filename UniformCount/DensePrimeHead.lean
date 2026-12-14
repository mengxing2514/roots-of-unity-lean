import UniformCount.DenseDefs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization

noncomputable section
namespace UniformCount.Dense
open Finset Real

/-! A coarse lower bound suffices because the cutoff is 2^64. -/

private theorem log_factorial_split (n : ℕ) :
    log (n.factorial : ℝ) =
      ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p := by
  have hs : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
      fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, n.factorial_ne_zero⟩⟩
  have hf : (n.factorial : ℝ) =
      ∏ p ∈ n.primesLE, (p : ℝ) ^ n.factorial.factorization p := by
    have h := Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
    rw [hs] at h
    exact_mod_cast h
  have hz : ∀ p ∈ n.primesLE, (p : ℝ) ^ n.factorial.factorization p ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)
  rw [hf, Real.log_prod hz]
  simp_rw [Real.log_pow]

private theorem log_factorial_lower (n : ℕ) :
    (n : ℝ) * (log n - 1) ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      norm_num
    have hn : (0 : ℝ) < n := by exact_mod_cast h
    have he := Real.log_le_sub_one_of_pos
      (show 0 < ((n : ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn.ne'] at he
    have hd : (n : ℝ) * (((n : ℝ) + 1) / n) = n + 1 := by field_simp
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
    nlinarith only [ih, hd, mul_le_mul_of_nonneg_left he hn.le]

private theorem log_factorial_upper (n : ℕ) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)

private theorem mul_val_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) * (log p / p) ≤ (n.factorial.factorization p : ℝ) * log p + log p := by
  have hval : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    have hc := Finset.single_le_sum (s := Ico 1 (Nat.log p n + 2))
      (f := fun j : ℕ => n / p ^ j) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by rw [mem_Ico]; omega)
    simpa only [pow_one] using hc
  have hmul : n < (n.factorial.factorization p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_of_le hval)
  have hr : (n : ℝ) ≤ ((n.factorial.factorization p : ℝ) + 1) * p := by
    exact_mod_cast hmul.le
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [← mul_div_assoc, div_le_iff₀ hp']
  nlinarith only [mul_le_mul_of_nonneg_right hr hl]

private theorem mul_val_upper (n p : ℕ) (hp : p.Prime) :
    (n.factorial.factorization p : ℝ) * log p ≤ (2 * (n : ℝ)) * (log p / p) := by
  have hb : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
  have hmul : p * n.factorial.factorization p ≤ 2 * n := calc
    _ ≤ 2 * (p - 1) * n.factorial.factorization p := Nat.mul_le_mul_right _ hb
    _ = 2 * (n - (p.digits n).sum) := by
      rw [mul_assoc, Nat.sub_one_mul_factorization_factorial hp]
    _ ≤ 2 * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hr : (p : ℝ) * (n.factorial.factorization p : ℝ) ≤ 2 * n := by
    exact_mod_cast hmul
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [← mul_div_assoc, le_div_iff₀ hp']
  nlinarith only [mul_le_mul_of_nonneg_right hr hl]

theorem prime_mass_upper (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ n.primesLE, log p / p ≤ log n + log 4 := by
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [Finset.mul_sum, mul_add]
  refine (sum_le_sum fun p hp => mul_val_lower n p (Nat.mem_primesLE.mp hp).2).trans ?_
  rw [sum_add_distrib, ← log_factorial_split, ← Chebyshev.theta_eq_sum_primesLE_log]
  exact add_le_add (log_factorial_upper n)
    (by rw [mul_comm]; exact Chebyshev.theta_le_log4_mul_x hr.le)

theorem prime_mass_lower (n : ℕ) (hn : 0 < n) :
    (log n - 1) / 2 ≤ ∑ p ∈ n.primesLE, log p / p := by
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (n : ℝ) by positivity)).mp
  rw [Finset.mul_sum, show 2 * (n : ℝ) * ((log n - 1) / 2) = n * (log n - 1) by ring]
  refine (log_factorial_lower n).trans ?_
  rw [log_factorial_split]
  exact sum_le_sum fun p hp => mul_val_upper n p (Nat.mem_primesLE.mp hp).2

end UniformCount.Dense
