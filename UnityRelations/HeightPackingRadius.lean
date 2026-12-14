module

public import UnityRelations.HeightPackingTensor
public import UnityRelations.HeightPackingWeight

/-! Cost of a rounded coordinate tuple. The total energy controls large
coordinates, while the scale product absorbs the change of basis. -/

@[expose] public section
noncomputable section

namespace Unity.HeightPacking

open Finset Real

namespace Code

variable {m : ℕ} {b : ℝ}

def rounded (C : Code m b) (x : C.I → ℤ) (j : C.J) : ℤ := ⌊C.T x j⌋

theorem rounded_injective_sum (C : Code m b) {x y : C.I → ℤ} (he : C.rounded x = C.rounded y) :
    linearSum C.e x = linearSum C.e y := C.injects _ _ (fun j => congrFun he j)

theorem energy_at_scale (C : Code m b) {Y : ℝ} (hY : 1 ≤ Y)
    (hm : (m : ℝ) ≤ Y^2 * m.totient) (x : C.I → ℤ)
    (hx : ∀ i, |(x i : ℝ)| ≤ Y) :
    (∑ j, (C.T x j / (C.A j * Y^2))^2) ≤ (m.totient : ℝ) := by
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  calc
    _ ≤ (∑ j, (C.T x j)^2 / C.A j) / Y^4 := by
      rw [sum_div]
      refine sum_le_sum fun j _ => ?_
      rw [div_pow, mul_pow, ← pow_mul, div_div]
      have hp := C.pos j
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith [C.ge j]) (by positivity)
    _ ≤ (∑ i, (x i : ℝ)^2) / Y^4 :=
      div_le_div_of_nonneg_right (C.energy x) (by positivity)
    _ ≤ (m : ℝ) * Y^2 / Y^4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hh := sum_le_sum (s := univ) (fun i _ =>
        (sq_le_sq.mpr ((hx i).trans (le_abs_self Y))))
      simpa only [sum_const, card_univ, C.cardI, nsmul_eq_mul] using hh
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < Y^4)]
      linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg Y)]

theorem rounded_cost (C : Code m b) {Y : ℝ} (hY : 2 ≤ Y)
    (hm : (m : ℝ) ≤ Y^2 * m.totient) (hb : b ≤ 4 * Real.log Y) (x : C.I → ℤ)
    (hx : ∀ i, |(x i : ℝ)| ≤ Y) :
    -Real.log (codeWeight (C.rounded x)) ≤ ((32 * m.totient : ℕ) : ℝ) * Real.log Y := by
  have hY' : 0 < Y := by linarith
  have hy : 1 ≤ Y := by linarith
  have hlog : 1/2 ≤ Real.log Y := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    exact le_trans (show 1/2 ≤ Real.log 2 by linarith) (Real.log_le_log (by norm_num) hY)
  have hs : ∑ j, Real.log (C.A j * Y^2) = (m.totient : ℝ) * (b + 2 * Real.log Y) := by
    simp only [Real.log_mul (C.pos _).ne' (pow_pos hY' 2).ne', Real.log_pow,
      sum_add_distrib, C.logs, sum_const, card_univ, C.cardJ, nsmul_eq_mul]
    push_cast
    ring
  rw [codeWeight, Real.log_prod (fun i _ => (cell_pos _).ne'), ← sum_neg_distrib]
  calc
    _ ≤ ∑ j, (7 + 2 * Real.log (C.A j * Y^2) + 2 * (C.T x j / (C.A j * Y^2))^2) :=
      sum_le_sum fun j _ => cell_cost (C.T x j) _
        (one_le_mul_of_one_le_of_one_le (C.ge j) (one_le_pow₀ hy))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hs, sum_const,
        card_univ, nsmul_eq_mul, C.cardJ, Nat.cast_mul, Nat.cast_ofNat]
      have hd : 0 ≤ (m.totient : ℝ) := Nat.cast_nonneg _
      linarith only [C.energy_at_scale hy hm x hx, mul_le_mul_of_nonneg_left hb hd,
        mul_le_mul_of_nonneg_left hlog hd, hd]

end Code
end Unity.HeightPacking
