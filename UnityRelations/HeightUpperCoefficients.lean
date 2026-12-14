module

public import UnityRelations.HeightUpperSeries

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Harmonic

open Unity.Correlation Finset
open scoped Classical

/-! Bounds uniform in the coefficient. The first marked copy gives
the lower bound; the extra copies cost a geometric factor. -/

variable {L U k : ℕ}

private def term (L U k r j : ℕ) : ℝ :=
  if j * (r + 1) ≤ k then (j : ℝ)⁻¹ ^ r * P L U (k - j * (r + 1)) else 0

private theorem contribution_eq (L U k r : ℕ) :
    (∑ i : Label L U, contribution L U k r i) = ∑ j ∈ Ioc L U, term L U k r j :=
  (sum_subtype (Ioc L U) (fun _ => Iff.rfl) (term L U k r)).symm

private theorem term_nonneg (L U k r j : ℕ) : 0 ≤ term L U k r j := by
  unfold term
  split
  · exact mul_nonneg (by positivity) (P_nonneg ..)
  · exact le_rfl

private theorem range_trim (L U k r : ℕ) :
    (∑ j ∈ Ioc L U, term L U k r j) = ∑ j ∈ Ioc L (min U k), term L U k r j := by
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Ioc, le_min_iff] at hi ⊢
    exact ⟨hi.1, hi.2.1⟩
  · intro i hi hi'
    have hk : k < i := by simp only [mem_Ioc, le_min_iff] at hi hi'; omega
    have hki : ¬ i * (r + 1) ≤ k := by rw [Nat.mul_succ]; omega
    simp [term, hki]

private theorem one_level (hl : 1 < L)
    (ih : ∀ j < k, 0 < j → P L U j ≤ 2 / (L : ℝ)) (r : ℕ) :
    (∑ j ∈ Ioc L (min U k), term L U k r j) ≤
      ((L : ℝ)⁻¹) ^ r * (1 + ((min U k - L : ℕ) : ℝ) * (2 / L)) := by
  let s := Ioc L (min U k)
  have he (j : ℕ) (hj : j ∈ s) :
      term L U k r j ≤ ((L : ℝ)⁻¹) ^ r *
        ((if j = k / (r + 1) then (1 : ℝ) else 0) + 2 / L) := by
    have hjL := (mem_Ioc.mp hj).1
    have hjp : 0 < j * (r + 1) := Nat.mul_pos (by omega) (by omega)
    have hr : ((j : ℝ)⁻¹) ^ r ≤ ((L : ℝ)⁻¹) ^ r :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity : 0 < (L : ℝ))
        (by exact_mod_cast hjL.le)) r
    unfold term
    split
    next h =>
      refine mul_le_mul hr ?_ (P_nonneg ..) (by positivity)
      by_cases hz : j * (r + 1) = k
      · have hx : j = k / (r + 1) := by rw [← hz, Nat.mul_div_cancel _ (by omega)]
        rw [hz, Nat.sub_self, P_zero, ite_eq_left hx]
        exact le_add_of_nonneg_right (by positivity)
      · exact (ih _ (by omega) (by omega)).trans (le_add_of_nonneg_left
          (by split <;> norm_num))
    next => exact mul_nonneg (by positivity) (add_nonneg (by split <;> norm_num) (by positivity))
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ j ∈ Ioc L (min U k), if j = k / (r + 1) then (1 : ℝ) else 0) + _ ≤ _
  simp only [s, Nat.card_Ioc, sum_ite_eq']
  split <;> simp

theorem P_upper (hl : 1 < L) (hL : L ≤ U) (hu : 2 * U ≤ L ^ 2) (hk : 0 < k) :
    P L U k ≤ 2 / (L : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hl' : (1 : ℝ) < L := by exact_mod_cast hl
    apply le_of_mul_le_mul_left _ hk'
    rw [recurrence (by omega : 1 ≤ L)]
    simp only [contribution_eq, range_trim]
    by_cases hmin : k ≤ L
    · have he : Ioc L (min U k) = ∅ := by ext j; simp [le_min_iff]; omega
      simp only [he, sum_empty, sum_const_zero]
      positivity
    let V := min U k
    have hvl : L ≤ V := le_min hL (by omega)
    have hvk : V ≤ k := min_le_right _ _
    have hvt : 2 * (V : ℝ) ≤ (L : ℝ) ^ 2 := by
      exact_mod_cast (show 2 * V ≤ L ^ 2 from (Nat.mul_le_mul_left _ (min_le_left _ _)).trans hu)
    have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (L : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hl')
    have hs := hg.summable.sum_le_tsum (range k) (fun _ _ => by positivity)
    rw [hg.tsum_eq] at hs
    refine (sum_le_sum (s := range k) (fun r _ => one_level hl ih r)).trans ?_
    rw [← sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hvk : (V : ℝ) ≤ k)
      (by positivity : (0 : ℝ) ≤ 2 / (L : ℝ)))
    rw [Nat.cast_sub hvl, show 1 - (L : ℝ)⁻¹ = (L - 1 : ℝ) / L by field_simp]
    have hdiff : (0 : ℝ) < L - 1 := by linarith
    field_simp
    nlinarith

private theorem first_level (hl : 1 ≤ L) (hk : 0 < k) :
    (∑ j ∈ Ioc L U, term L U k 0 j) ≤ (k : ℝ) * P L U k := by
  rw [recurrence hl]
  simp only [contribution_eq]
  exact single_le_sum (f := fun r => ∑ j ∈ Ioc L U, term L U k r j)
    (fun r _ => sum_nonneg (fun j _ => term_nonneg ..)) (mem_range.mpr hk)

theorem P_lower (hl : 1 ≤ L) (hk : L < k) (hu : k ≤ U) :
    1 / (2 * (L : ℝ) + 1) ≤ P L U k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk' : 0 < k := by omega
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk'
    apply le_of_mul_le_mul_left _ hkr
    refine le_trans ?_ (first_level hl hk')
    let s := Ioc L (k - L - 1)
    have hsub : insert k s ⊆ Ioc L U := by
      intro j hj
      simp only [s, mem_insert, mem_Ioc] at hj ⊢
      omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => term_nonneg ..))
    have hkn : k ∉ s := by simp [s]; omega
    rw [sum_insert hkn, show term L U k 0 k = 1 by simp [term, P_zero]]
    have hval (j : ℕ) (hj : j ∈ s) : 1 / (2 * (L : ℝ) + 1) ≤ term L U k 0 j := by
      have hj' := mem_Ioc.mp hj
      have hjk : j ≤ k := by omega
      simpa [term, hjk] using ih (k-j) (by omega) (by omega) (by omega)
    refine le_trans ?_ (add_le_add (le_refl 1) (sum_le_sum hval))
    rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
    have hnum : (k : ℝ) ≤ 2 * L + 1 + ((k - L - 1 - L : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2 * L + 1 + (k - L - 1 - L) by omega)
    field_simp
    linarith

end Unity.HeightUpper.Harmonic
end
