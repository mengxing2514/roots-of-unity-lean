module

public import UnityRelations.LeafPotentialDefs
public import Mathlib.Data.Fintype.BigOperators

/-! # Adjoining independent geometric coefficients -/

@[expose] public section
noncomputable section
namespace Unity.LeafPotential
open Unity.Correlation Unity.LeafShift Finset
open scoped Classical

variable {ι J G : Type*} [Fintype ι] [Fintype J] [AddCommGroup G] {P : ℕ}

private def pack (ι J : Type*) : Config J × Config ι ≃ Config (ι ⊕ J) where
  toFun p := Sum.elim p.2 p.1
  invFun u := (fun j => u (.inr j), fun i => u (.inl i))
  left_inv _ := rfl
  right_inv u := by funext i; cases i <;> rfl

private theorem pack_value (a : ι → G) (v : J → G) (w : Config J) (u : Config ι) :
    value (Sum.elim a v) (pack ι J (w,u)) = value a u + value v w := by
  rw [value, Fintype.sum_sum_type]
  rfl

private theorem pack_weight (P : ℕ) (w : Config J) (u : Config ι) :
    weight (t P) (pack ι J (w,u)) = weight (t P) u * weight (t P) w := by
  rw [weight, Fintype.prod_sum_type]
  rfl

theorem weight_total (J : Type*) [Fintype J] (hP : 2 ≤ P) :
    HasSum (weight (t P : J → ℝ)) (((P : ℝ)^12)^Fintype.card J) := by
  have h := hasSum_weight (ι := J) (t_nonneg hP) (t_lt_one hP)
  have he : ((1-rate P)⁻¹)^2 = (P : ℝ)^12 := by
    rw [rate, sub_sub_cancel, one_div, inv_inv, ← pow_mul]
  simp only [t, he, prod_const, card_univ] at h
  exact h

theorem F_extend (a : ι → G) (v : J → G) (hP : 2 ≤ P) (x : G) :
    F (Sum.elim a v) (t P) x =
      ∑' w : Config J, weight (t P) w * F a (t P) (x - value v w) := by
  have hs := summable_restrict (summable_weight (ι := ι ⊕ J) (t_nonneg hP) (t_lt_one hP))
    (fun z => value (Sum.elim a v) z = x)
  have h := (pack ι J).summable_iff.mpr hs
  rw [F, ← (pack ι J).tsum_eq]
  refine h.tsum_prod.trans ?_
  refine tsum_congr fun w => ?_
  rw [F, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  simp only [Function.comp_apply, pack_value, pack_weight, eq_sub_iff_add_eq, mul_ite, mul_zero]
  rw [mul_comm]

theorem F_free (a : ι → G) (J : Type*) [Fintype J] (hP : 2 ≤ P) (x : G) :
    F (free a J) (t P) x = F a (t P) x * ((P : ℝ)^12)^Fintype.card J := by
  rw [free, F_extend a _ hP]
  have he (w : Config J) : value (fun _ : J => (0 : G)) w = 0 := by simp [value]
  simp only [he, sub_zero]
  rw [tsum_mul_right, (weight_total J hP).tsum_eq, mul_comm]

theorem F_col_le (a : ι → G) (b : ι → ℂ) (Q : J → ℂ) (hP : 2 ≤ P) :
    F (col a b Q) (t P) 0 ≤ F (joint a b) (t P) 0 * ((P : ℝ)^12)^Fintype.card J := by
  let v (j : J) : G × ℂ := (0, Q j)
  rw [col, F_extend _ _ hP, mul_comm (F (joint a b) (t P) 0)]
  have hs := (weight_total J hP).mul_right (F (joint a b) (t P) 0)
  have hb (w : Config J) : weight (t P) w * F (joint a b) (t P) (0 - value v w) ≤
      weight (t P) w * F (joint a b) (t P) 0 :=
    mul_le_mul_of_nonneg_left (F_le_F_zero _ (t_nonneg hP) (t_lt_one hP) _)
      (weight_nonneg (t_nonneg hP) _)
  have hl := Summable.of_nonneg_of_le
    (fun w => mul_nonneg (weight_nonneg (t_nonneg hP) w) (F_nonneg _ (t_nonneg hP) _))
    hb hs.summable
  exact (hl.tsum_le_tsum hb hs.summable).trans hs.tsum_eq.le

end Unity.LeafPotential
end
