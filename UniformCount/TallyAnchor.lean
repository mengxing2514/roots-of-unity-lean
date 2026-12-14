import UniformCount.TallyTransfer

/-!
# Counting with a fixed anchor column

The rotation cancels before the level estimate is used. This version needs
only N log₂ M and the costs of the other k − 1 columns. It does not assume a
comparison of the row count with the common order.
-/

noncomputable section
namespace UniformCount.Tally

open Real
open scoped Classical

/-- Cancel the entropy of the hidden permutations when the anchor column
is left in place. The only bound on the observed table is d log₂ m. -/
theorem anchor_count_from_shuffle {k N m M : ℕ} {d S : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hm : 0 < m) (hM : 0 < M)
    (hd : d = (N : ℝ) * k) (hupper : m ≤ 2 * N * k)
    (hcode : (N : ℝ) * logb 2 ((m : ℝ) * M) + k * logb 2 (N.factorial : ℝ) ≤
      d * logb 2 (m : ℝ) + logb 2 (N.factorial : ℝ) + d + d * S) :
    (N : ℝ) * logb 2 (M : ℝ) ≤
      ((k : ℝ) - 1) * N * logb 2 (3 * exp 1 * k) + d + d * S := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hupper' : (m : ℝ) ≤ 2 * N * k := by exact_mod_cast hupper
  have he : (8 : ℝ) ≤ 3 * exp 1 := by linarith only [exp_one_gt_d9]
  have hfour : (2 : ℝ)^2 * m ≤ (N : ℝ) * (3 * exp 1 * k) := by
    linarith only [hupper', mul_le_mul_of_nonneg_right he
      (show (0 : ℝ) ≤ (N : ℝ) * k by positivity)]
  have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hfour
  have ht : logb 2 2 = 1 := div_self (log_pos (by norm_num)).ne'
  rw [logb_mul (by positivity) hm'.ne', logb_mul hn.ne' (by positivity), logb_pow, ht] at hlog
  norm_num at hlog
  have hcol : (N : ℝ) * logb 2 (m : ℝ) - logb 2 (N.factorial : ℝ) ≤
      (N : ℝ) * logb 2 (3 * exp 1 * k) := by
    linarith only [factorial_bits_lower N, mul_le_mul_of_nonneg_left hlog hn.le]
  rw [logb_mul hm'.ne' hM'.ne'] at hcode
  subst d
  linarith only [hcode, mul_le_mul_of_nonneg_left hcol (sub_nonneg.mpr hk')]

/-- Divide the anchored counting inequality by the positive number of rows. -/
theorem anchor_row_log {k N M : ℕ} {d S : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hd : d = (N : ℝ) * k)
    (hc : (N : ℝ) * logb 2 (M : ℝ) ≤
      ((k : ℝ) - 1) * N * logb 2 (3 * exp 1 * k) + d + d * S) :
    logb 2 (M : ℝ) ≤ (k : ℝ) * logb 2 (3 * exp 1 * k) + k + (k : ℝ) * S := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (1 : ℝ) ≤ 3 * exp 1 := by linarith only [add_one_le_exp 1]
  have hl := logb_nonneg (by norm_num : (1 : ℝ) < 2) (one_le_mul_of_one_le_of_one_le he hk')
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ hn
  subst d
  linarith only [hc, mul_nonneg hn.le hl]

/-- Direct anchored form of the final count, for a variable starting level. -/
theorem count_of_anchor_log_at {t k N M : ℕ} {d S : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hd : d = (N : ℝ) * k)
    (hc : (N : ℝ) * logb 2 (M : ℝ) ≤
      ((k : ℝ) - 1) * N * logb 2 (3 * exp 1 * k) + d + d * S)
    (hS : S ≤ 800000 + 3 * t) :
    M ≤ k.factorial * 2 ^ ((1000000 + 3 * t) * k) := by
  have hr := anchor_row_log hk hN hd hc
  -- The normalized right side is the one-row case of the logarithmic lemma.
  refine count_of_log_at (N := 1) (m := 1) hk (by decide) le_rfl le_rfl ?_ hS
  simpa using hr

theorem count_of_anchor_log {k N M : ℕ} {d S : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hd : d = (N : ℝ) * k)
    (hc : (N : ℝ) * logb 2 (M : ℝ) ≤
      ((k : ℝ) - 1) * N * logb 2 (3 * exp 1 * k) + d + d * S)
    (hS : S ≤ 800000) :
    M ≤ k.factorial * 2 ^ (1000000 * k) :=
  count_of_anchor_log_at (t := 0) hk hN hd hc (by simpa using hS)

/-- Anchored experiments use the normalized counting inequality directly. -/
structure AnchoredExperiment (k M t : ℕ) (Q : ℝ) where
  N : ℕ
  J : ℕ
  d : ℝ
  h : ℕ → ℝ
  K : ℕ → ℝ
  rows_pos : 0 < N
  slots : d = (N : ℝ) * k
  count : (N : ℝ) * logb 2 (M : ℝ) ≤
    ((k : ℝ) - 1) * N * logb 2 (3 * exp 1 * k) + d + d * (∑ j ∈ Finset.range J, h j)
  lower : ∀ j, 0 ≤ h j
  upper : ∀ j, h j ≤ 1
  anti : Antitone h
  cost_nonneg : ∀ j, 0 ≤ K j
  difference : ∀ j, 1 ≤ j → j ≤ J →
    K j ≤ d * (3 * (h (j-1) - h j) + (h j - h (j+1)))
  level : ∀ j, t ≤ j → j < J → Layer N j Q d (h j) (K j) (K (j+1))

variable {k M t : ℕ} {Q : ℝ}

theorem AnchoredExperiment.sum_bound (E : AnchoredExperiment k M t Q)
    (hk : 0 < k) (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t) :
    ∑ j ∈ Finset.range E.J, E.h j < 750000 + 3 * t := by
  have hd : 0 < E.d := by
    rw [E.slots]
    have hn := E.rows_pos
    positivity
  exact sum_lt_of_mask_at ht hQ hd E.lower E.upper E.anti E.cost_nonneg E.difference
    (fun j hj hj' => (E.level j hj hj').step)

theorem AnchoredExperiment.bound (E : AnchoredExperiment k M t Q)
    (hk : 0 < k) (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t) :
    M ≤ k.factorial * 2 ^ ((1000000 + 3 * t) * k) := by
  exact count_of_anchor_log_at (t := t) hk E.rows_pos E.slots E.count
    (by linarith only [E.sum_bound hk ht hQ])

theorem AnchoredExperiment.bound26 (E : AnchoredExperiment k M 26 Q)
    (hk : 0 < k) (hQ : Q ≤ (2 : ℝ)^26) :
    M ≤ k.factorial * 2 ^ (1000000 * k) := by
  have hs := E.sum_bound hk (by decide) hQ
  norm_num at hs
  exact count_of_anchor_log hk E.rows_pos E.slots E.count (by linarith only [hs])

end UniformCount.Tally
