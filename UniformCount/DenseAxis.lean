import UniformCount.DenseDefs

/-!
The one-dimensional measurements used on a fibre of size p.  At each
positive index j, subtract the average of the preceding coordinates.
-/

namespace UniformCount.Dense
noncomputable section

private def axisVector {p : ℕ} (j i : Fin p) : ℝ :=
  (if i = j then 1 else 0) - (if i < j then (j.val : ℝ)⁻¹ else 0)

private theorem axis_filter {p : ℕ} (j : Fin p) :
    Finset.univ.filter (fun i => i < j) = Finset.Iio j := by
  ext i
  simp

private theorem axis_dot {p : ℕ} [NeZero p] (j : Fin p) (hj : 0 < j.val)
    (f : Fin p → ℝ) (hf : ∀ i, i < j → f i = f 0) :
    ∑ i, axisVector j i * f i = f j - f 0 := by
  have hj' : (j.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hm : ∑ i ∈ Finset.Iio j, (j.val : ℝ)⁻¹ * f i = f 0 := by
    calc
      _ = ∑ _i ∈ Finset.Iio j, (j.val : ℝ)⁻¹ * f 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hf i (Finset.mem_Iio.mp hi)]
      _ = _ := by
        rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hj', one_mul]
  simp only [axisVector, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  rw [Fintype.sum_ite_eq', ← Finset.sum_filter, axis_filter, hm]

private theorem axis_length {p : ℕ} (j : Fin p) (hj : 0 < j.val) :
    length (axisVector j) ≤ 1 + (j.val : ℝ)⁻¹ / 2 := by
  have hj' : 0 < (j.val : ℝ) := Nat.cast_pos.mpr hj
  have hs (i : Fin p) : axisVector j i ^ 2 =
      (if i = j then 1 else 0) + (if i < j then ((j.val : ℝ)⁻¹)^2 else 0) := by
    by_cases hi : i = j
    · subst i
      simp [axisVector]
    · by_cases hl : i < j <;> simp [axisVector, hi, hl]
  rw [length, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp_rw [hs]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', ← Finset.sum_filter, axis_filter,
    Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [show (j.val : ℝ) * (j.val : ℝ)⁻¹ ^ 2 = (j.val : ℝ)⁻¹ by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hj'.ne', one_mul]]
  nlinarith [sq_nonneg (j.val : ℝ)⁻¹]

private theorem harmonic_axis (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hstep := Real.log_le_sub_one_of_pos
      (div_pos hpos (show 0 < (n : ℝ) + 1 by positivity))
    rw [Real.log_div hpos.ne' (by positivity),
      show (n : ℝ) / (n + 1) - 1 = -((n : ℝ) + 1)⁻¹ by field_simp; ring] at hstep
    linarith

private def positiveAxis {p : ℕ} (j : Fin (p - 1)) : Fin p :=
  ⟨j.val + 1, by omega⟩

private theorem axis_total (p : ℕ) (hp : 2 ≤ p) :
    ∑ j : Fin (p - 1), length (axisVector (positiveAxis j)) ≤ (p : ℝ) * gain p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hm : (∑ j : Fin (p - 1), ((j.val : ℝ) + 1)⁻¹) ≤ 1 + Real.log (p : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1)⁻¹)]
    apply (harmonic_axis (p - 1) (by omega)).trans
    exact add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (by omega)))
  calc
    _ ≤ ∑ j : Fin (p - 1), (1 + ((j.val : ℝ) + 1)⁻¹ / 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [positiveAxis, Nat.cast_add, Nat.cast_one] using
        axis_length (positiveAxis j) (Nat.succ_pos j.val)
    _ ≤ (p : ℝ) + (Real.log p - 1) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ← Finset.sum_div]
      linarith
    _ = (p : ℝ) * ((Real.log p - 1) / (2 * (p : ℝ)) + 1) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp'.le

/-- A family of zero-sum vectors which detects the first departure from a
constant sequence, with the total length needed for the product estimate. -/
theorem axis_exists (p : ℕ) [NeZero p] (hp : 2 ≤ p) :
    ∃ (B : Type) (_ : Fintype B) (c : B → Fin p → ℝ),
      (∑ j, length (c j)) ≤ (p : ℝ) * gain p ∧
      (∀ j, (∑ i, c j i) = 0) ∧
      (∀ (f : Fin p → ℝ) (i : Fin p), (∀ k : Fin p, k < i → f k = f 0) →
        f i ≠ f 0 → ∃ j, (∑ k, c j k * f k) = f i - f 0) := by
  refine ⟨Fin (p - 1), inferInstance, fun j => axisVector (positiveAxis j),
    axis_total p hp, ?_, ?_⟩
  · intro j
    simpa using axis_dot (positiveAxis j) (Nat.succ_pos j.val) (fun _ => 1) (fun _ _ => rfl)
  · intro f i hi hne
    have hi' : 0 < i.val := Fin.val_pos_iff.mpr
      (Fin.pos_iff_ne_zero.mpr (fun h => hne (congrArg f h)))
    let j : Fin (p - 1) := ⟨i.val - 1, by omega⟩
    have hj : positiveAxis j = i := Fin.ext (Nat.sub_add_cancel hi')
    refine ⟨j, ?_⟩
    change (∑ k, axisVector (positiveAxis j) k * f k) = f i - f 0
    rw [hj]
    exact axis_dot i hi' f hi

end
end UniformCount.Dense
