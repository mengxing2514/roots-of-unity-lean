import UniformCount.DenseDefs
import UniformCount.TallyEntropy

/-!
An integer statistic with second moment M has entropy at most 8 √M bits.
Encode signs by alternating natural indices k. For t > 0, the weights
t / (t + k(k+1)) sum to at most 1+t by telescoping.
-/

namespace UniformCount.Dense

open Finset
open scoped Classical

noncomputable section

private def indexZ (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

private theorem indexZ_inj : Function.Injective indexZ := by
  intro x y h
  unfold indexZ at h
  split at h <;> split at h <;> omega

private theorem indexZ_cost (z : ℤ) :
    (indexZ z : ℝ) * (indexZ z + 1 : ℝ) ≤ 6 * (z : ℝ)^2 := by
  by_cases hz : z = 0
  · subst z
    norm_num [indexZ]
  have hk : indexZ z ≤ 2 * z.natAbs := by
    unfold indexZ
    split <;> omega
  have hk' : indexZ z + 1 ≤ 3 * z.natAbs := by omega
  have h : indexZ z * (indexZ z + 1) ≤ 6 * z.natAbs ^ 2 := by
    simpa only [show 2 * z.natAbs * (3 * z.natAbs) = 6 * z.natAbs ^ 2 by ring]
      using Nat.mul_le_mul hk hk'
  have h' : (indexZ z : ℝ) * (indexZ z + 1 : ℝ) ≤ 6 * (z.natAbs : ℝ)^2 :=
    by exact_mod_cast h
  simpa only [Nat.cast_natAbs, Int.cast_abs, sq_abs] using h'

private def weightZ (t : ℝ) (k : ℕ) : ℝ :=
  t / (t + (k : ℝ) * (k + 1))

private theorem weightZ_pos {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 < weightZ t k := by
  unfold weightZ
  positivity

private theorem weightZ_range {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∑ k ∈ range (n+1), weightZ t k ≤ 1 + t - t / (n + 1 : ℝ) := by
  induction n with
  | zero => simp [weightZ, ht.ne']
  | succ n ih =>
    rw [sum_range_succ]
    apply (add_le_add ih (le_refl _)).trans
    have h : weightZ t (n+1) ≤ t / ((n + 1 : ℝ) * (n + 1 + 1)) := by
      rw [weightZ, Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_left ht.le (by positivity) (le_add_of_nonneg_left ht.le)
    rw [Nat.cast_add, Nat.cast_one]
    apply (add_le_add le_rfl h).trans
    exact le_of_eq (by field_simp; ring)

private theorem weightZ_sum {t : ℝ} (ht : 0 < t) (A : Finset ℕ) :
    ∑ k ∈ A, weightZ t k ≤ 1 + t := by
  have hA : A ⊆ range (A.sup id + 1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  apply (sum_le_sum_of_subset_of_nonneg hA
    (fun k _ _ => (weightZ_pos ht k).le)).trans
  exact (weightZ_range ht _).trans (sub_le_self _ (by positivity))

private theorem priceZ {t Z : ℝ} (ht : 0 < t) (hZ : 0 < Z) (hsize : Z ≤ 1 + t)
    (z : ℤ) :
    -Real.logb 2 (weightZ t (indexZ z) / Z) ≤
      (t + 6 * (z : ℝ)^2 / t) / Real.log 2 := by
  have hp := weightZ_pos ht (indexZ z)
  have hm : -Real.log (weightZ t (indexZ z)) ≤ 6 * (z : ℝ)^2 / t := by
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hl
    apply hl.trans
    rw [weightZ, inv_div]
    rw [sub_le_iff_le_add, div_le_iff₀ ht]
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul]
    linarith only [indexZ_cost z]
  unfold Real.logb
  rw [← neg_div, Real.log_div hp.ne' hZ.ne']
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith only [hm, Real.log_le_sub_one_of_pos hZ, hsize]

/-- An adjustable entropy bound; t is any positive scale. -/
private theorem entropyZ_param {Ω : Type} {s : Finset Ω} (hs : s.Nonempty)
    (r : Ω → ℤ) {t : ℝ} (ht : 0 < t) :
    ent s r ≤ (t + 6 * mean s (fun w => (r w : ℝ)^2) / t) / Real.log 2 := by
  let A := insert 0 (s.image (fun w => indexZ (r w)))
  let X (w : Ω) : A := if hw : w ∈ s
    then ⟨indexZ (r w), mem_insert_of_mem (mem_image_of_mem _ hw)⟩
    else ⟨0, mem_insert_self _ _⟩
  have hX (w : Ω) (hw : w ∈ s) : (X w).val = indexZ (r w) := by
    simp only [X, dite_eq_left hw]
  have decode : ent s r ≤ ent s X := by
    apply ent_le_of_factors
    intro u hu v hv he
    apply indexZ_inj
    rw [← hX u hu, ← hX v hv, he]
  let Z := ∑ k ∈ A, weightZ t k
  have hZ : 0 < Z := sum_pos (fun i _ => weightZ_pos ht i)
    ⟨0, mem_insert_self _ _⟩
  let prob (k : A) := weightZ t k.val / Z
  have hnorm : ∑ k, prob k = 1 := by
    unfold prob
    rw [← sum_div, sum_coe_sort]
    exact div_self hZ.ne'
  have cost := Tally.ent_le_cross s X prob (fun k => div_pos (weightZ_pos ht _) hZ) hnorm
  apply (decode.trans cost).trans
  have hpoint (w : Ω) (hw : w ∈ s) :
      -Real.logb 2 (prob (X w)) ≤ (t + 6 * (r w : ℝ)^2 / t) / Real.log 2 := by
    unfold prob
    rw [hX w hw]
    exact priceZ ht hZ (weightZ_sum ht A) _
  apply (mean_mono hpoint).trans
  rw [mean_div_const, mean_add, mean_const hs, mean_div_const, mean_const_mul]

theorem integer_entropy_eight {Ω : Type} (s : Finset Ω) (r : Ω → ℤ) :
    ent s r ≤ 8 * Real.sqrt (mean s (fun w => (r w : ℝ)^2)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let m := mean s (fun w => (r w : ℝ)^2)
  let σ := Real.sqrt m
  have hm : 0 ≤ m := mean_nonneg (fun w _ => sq_nonneg (r w : ℝ))
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hsq : σ ^ 2 = m := Real.sq_sqrt hm
  have hl : (5 : ℝ) / 8 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change ent s r ≤ 8 * σ
  rcases hσ.eq_or_lt with h0 | hp
  · have hm0 : m = 0 := by rw [← hsq, ← h0]; norm_num
    rw [← h0, mul_zero]
    by_contra! he
    have h := entropyZ_param hs r (show 0 < ent s r / 4 by positivity)
    change ent s r ≤ (ent s r / 4 + 6 * m / (ent s r / 4)) / Real.log 2 at h
    rw [hm0, mul_zero, zero_div, add_zero, le_div_iff₀ hlog] at h
    linarith only [he, h, mul_le_mul_of_nonneg_left hl he.le]
  · apply (entropyZ_param hs r (show 0 < 2 * σ by positivity)).trans
    change (2 * σ + 6 * m / (2 * σ)) / Real.log 2 ≤ 8 * σ
    have he : 6 * m / (2 * σ) = 3 * σ := by
      rw [← hsq]
      field_simp
      ring
    rw [he, div_le_iff₀ hlog]
    linarith only [mul_le_mul_of_nonneg_left hl hp.le]

theorem integer_entropy {Ω : Type} (s : Finset Ω) (r : Ω → ℤ) :
    ent s r ≤ 512 * Real.sqrt (mean s (fun w => (r w : ℝ)^2)) :=
  (integer_entropy_eight s r).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

end
end UniformCount.Dense
