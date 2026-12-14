import UniformCount.Tally
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The final factorial bound from the entropy inequality

All logarithms in the input use base two.  We prove the factorial lower
bound by induction, then cancel the rotation and row labelling costs in
inequality (1).  The theorem `count_of_mask` combines this with the level sum.
-/

noncomputable section
namespace UniformCount.Tally

open Real

private lemma logb_two : logb 2 2 = 1 := by
  exact div_self (ne_of_gt (log_pos (by norm_num : (1 : ℝ) < 2)))

/-- The elementary factorial estimate in natural logarithms, valid also at zero. -/
lemma factorial_log_lower (k : ℕ) :
    (k : ℝ) * log k - k ≤ log (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      log_mul (by positivity) hfac.ne']
    by_cases hz : k = 0
    · subst k
      norm_num
    have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hx : 0 < (k : ℝ) + 1 := by positivity
    have hd := log_le_sub_one_of_pos (div_pos hx hk)
    rw [log_div hx.ne' hk.ne'] at hd
    have he : (k : ℝ) * (log ((k : ℝ) + 1) - log k) ≤ 1 := by
      calc
        _ ≤ (k : ℝ) * (((k : ℝ) + 1) / k - 1) := mul_le_mul_of_nonneg_left hd hk.le
        _ = 1 := by field_simp; ring
    linarith only [ih, he]

lemma factorial_bits_lower (k : ℕ) :
    (k : ℝ) * logb 2 k ≤ logb 2 (k.factorial : ℝ) + 2 * k := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hhalf : (1 : ℝ) / 2 ≤ log 2 := by linarith only [log_two_gt_d9]
  unfold logb
  field_simp
  linarith only [factorial_log_lower k, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg k)]

lemma factorial_bits_upper {N m : ℕ} (hNm : N ≤ m) :
    logb 2 (N.factorial : ℝ) ≤ (N : ℝ) * logb 2 m := by
  have hpow : (N.factorial : ℝ) ≤ (m : ℝ) ^ N := by
    exact_mod_cast (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left hNm N)
  have hfac : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hfac hpow
  rwa [logb_pow] at hl

private lemma column_bits {k : ℕ} (hk : 0 < k) :
    logb 2 (3 * exp 1 * k) ≤ 4 + logb 2 k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : 3 * exp 1 ≤ (2 : ℝ) ^ 4 := by linarith only [exp_one_lt_d9]
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) he
  rw [logb_pow, logb_two] at hl
  norm_num at hl
  rw [logb_mul (by positivity) hk'.ne']
  linarith only [hl]

/-- Remove the logarithm to obtain a natural number bound. -/
theorem count_of_bits_at {A k M : ℕ}
    (hbits : logb 2 (M : ℝ) ≤ logb 2 (k.factorial : ℝ) + (A : ℝ) * k) :
    M ≤ k.factorial * 2 ^ (A * k) := by
  by_cases hz : M = 0
  · subst M
    exact Nat.zero_le _
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hreal : (M : ℝ) ≤ (k.factorial : ℝ) * (2 : ℝ) ^ (A * k) := by
    apply (logb_le_logb (by norm_num : (1 : ℝ) < 2) hM (by positivity)).mp
    rw [logb_mul hfac.ne' (by positivity), logb_pow, logb_two]
    push_cast
    linarith only [hbits]
  exact_mod_cast hreal

theorem count_of_bits {k M : ℕ}
    (hbits : logb 2 (M : ℝ) ≤ logb 2 (k.factorial : ℝ) + 1000000 * k) :
    M ≤ k.factorial * 2 ^ (1000000 * k) := by
  exact count_of_bits_at (A := 1000000) (by simpa using hbits)

/-- The case `m < k` requires only the trivial bound for the free coordinates. -/
theorem count_of_small_order {k m M : ℕ} (hm : m < k) (hM : M ≤ m ^ (k-1)) :
    M ≤ k.factorial * 2 ^ (1000000 * k) := by
  have hk : 0 < k := Nat.zero_lt_of_lt hm
  have hp : m ^ (k-1) ≤ k ^ k :=
    (Nat.pow_le_pow_left hm.le _).trans (Nat.pow_le_pow_right hk (Nat.sub_le k 1))
  refine hM.trans (hp.trans (count_of_bits (k := k) ?_))
  rw [Nat.cast_pow, logb_pow]
  linarith only [factorial_bits_lower k, Nat.cast_nonneg (α := ℝ) k]

/-- Inequality (1), the column entropy bound and the level sum imply the
factorial estimate.  The only comparison between `N` and `m` needed here is `N ≤ m`. -/
theorem count_of_log_at {t k N m M : ℕ} {Y S : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hNm : N ≤ m)
    (hY : Y ≤ (N : ℝ) * k * logb 2 (3 * exp 1 * k))
    (hcount : (N : ℝ) * logb 2 ((m : ℝ) * M) ≤
      Y + logb 2 (N.factorial : ℝ) + (N : ℝ) * k + (N : ℝ) * k * S)
    (hS : S ≤ 800000 + 3 * t) :
    M ≤ k.factorial * 2 ^ ((1000000 + 3 * t) * k) := by
  by_cases hz : M = 0
  · subst M
    exact Nat.zero_le _
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hm : 0 < (m : ℝ) := by exact_mod_cast hN.trans_le hNm
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 ≤ (N : ℝ) * k := by positivity
  rw [logb_mul hm.ne' hM.ne'] at hcount
  have hY' := hY.trans (mul_le_mul_of_nonneg_left (column_bits hk) hd)
  have hsmall : logb 2 (M : ℝ) ≤ (k : ℝ) * logb 2 k + (800005 + 3 * t) * k := by
    apply le_of_mul_le_mul_left _ hN'
    linarith only [hcount, hY', factorial_bits_upper hNm, mul_le_mul_of_nonneg_left hS hd]
  apply count_of_bits_at
  push_cast
  linarith only [hsmall, factorial_bits_lower k, Nat.cast_nonneg (α := ℝ) k]

theorem count_of_log {k N m M : ℕ} {Y S : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hNm : N ≤ m)
    (hY : Y ≤ (N : ℝ) * k * logb 2 (3 * exp 1 * k))
    (hcount : (N : ℝ) * logb 2 ((m : ℝ) * M) ≤
      Y + logb 2 (N.factorial : ℝ) + (N : ℝ) * k + (N : ℝ) * k * S)
    (hS : S ≤ 800000) :
    M ≤ k.factorial * 2 ^ (1000000 * k) := by
  exact count_of_log_at (t := 0) hk hN hNm hY hcount (by simpa using hS)

/-- The combined bound for any collision constant controlled by the starting level. -/
theorem count_of_mask_at {k N m M J t : ℕ} {Q d Y : ℝ} {h K : ℕ → ℝ}
    (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t)
    (hk : 0 < k) (hN : 0 < N) (hNm : N ≤ m) (hd : d = (N : ℝ) * k)
    (hY : Y ≤ d * logb 2 (3 * exp 1 * k))
    (hcount : (N : ℝ) * logb 2 ((m : ℝ) * M) ≤
      Y + logb 2 (N.factorial : ℝ) + d + d * (∑ j ∈ Finset.range J, h j))
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hanti : Antitone h)
    (hK0 : ∀ j, 0 ≤ K j)
    (hK : ∀ j, 1 ≤ j → j ≤ J →
      K j ≤ d * (3 * (h (j-1) - h j) + (h j - h (j+1))))
    (hmask : ∀ j, t ≤ j → j < J →
      d * h j ≤ 180 * K j + 7600 * (K j + K (j+1)) +
        (4 + η * j) * (7600 * (K j + K (j+1)) + 3300 * K j + Q / (2 : ℝ)^j * d) +
        4 * maskProb j * d) :
    M ≤ k.factorial * 2 ^ ((1000000 + 3 * t) * k) := by
  subst d
  have hd' : 0 < (N : ℝ) * k := by positivity
  have hs := sum_lt_of_mask_at ht hQ hd' h0 h1 hanti hK0 hK hmask
  exact count_of_log_at (t := t) hk hN hNm hY hcount (by linarith only [hs])

/-- Combine (1), the column bound, (3) and the two mask costs. -/
theorem count_of_mask {k N m M J : ℕ} {d Y : ℝ} {h K : ℕ → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hNm : N ≤ m) (hd : d = (N : ℝ) * k)
    (hY : Y ≤ d * logb 2 (3 * exp 1 * k))
    (hcount : (N : ℝ) * logb 2 ((m : ℝ) * M) ≤
      Y + logb 2 (N.factorial : ℝ) + d + d * (∑ j ∈ Finset.range J, h j))
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hanti : Antitone h)
    (hK0 : ∀ j, 0 ≤ K j)
    (hK : ∀ j, 1 ≤ j → j ≤ J →
      K j ≤ d * (3 * (h (j-1) - h j) + (h j - h (j+1))))
    (hmask : ∀ j, 26 ≤ j → j < J →
      d * h j ≤ 180 * K j + 7600 * (K j + K (j+1)) +
        (4 + η * j) * (7600 * (K j + K (j+1)) + 3300 * K j + dyadic j * d) +
        4 * maskProb j * d) :
    M ≤ k.factorial * 2 ^ (1000000 * k) := by
  subst d
  have hd' : 0 < (N : ℝ) * k := by positivity
  exact count_of_log hk hN hNm hY hcount
    (sum_lt_of_mask hd' h0 h1 hanti hK0 hK hmask).le

end UniformCount.Tally
