module

public import UnityRelations.HeightUpperCoefficients
public import UnityRelations.AxisModelBasic

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Harmonic

open Unity.Correlation Finset
open scoped Classical

/-! The autocorrelation gives an almost flat nonzero band, separated
from the unit peak at the origin by a uniform factor. -/

variable {L U : ℕ}

def a (i : Label L U) : ℤ := i.val

def model (U : ℕ) (hL : 1 ≤ L) : Model where
  ι := Label L U
  G := ℤ
  a := a
  t := param
  t_pos := param_pos
  t_lt_one := param_lt hL

private def signs (L U : ℕ) : ((Label L U → ℕ) × (Label L U → ℕ)) ≃ Config (Label L U) where
  toFun z i := (z.1 i, z.2 i)
  invFun u := (fun i => (u i).1, fun i => (u i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem signs_value (z : (Label L U → ℕ) × (Label L U → ℕ)) :
    value a (signs L U z) = (amount z.1 : ℤ) - amount z.2 := by
  simp [value, signs, a, amount, mul_sub, sum_sub_distrib, mul_comm]

private theorem signs_weight (z : (Label L U → ℕ) × (Label L U → ℕ)) :
    weight param (signs L U z) = wt z.1 * wt z.2 := by
  simp [weight, signs, wt, pow_add, prod_mul_distrib]

private theorem P_summable (hL : 1 ≤ L) (k : ℕ) :
    Summable (fun u : Label L U → ℕ => if amount u = k then wt u else 0) := by
  exact (wt_hasSum hL).summable.of_nonneg_of_le
    (fun u => by split <;> [exact wt_nonneg _; exact le_rfl])
    (fun u => by split <;> [exact le_rfl; exact wt_nonneg _])

theorem autocorr (hL : 1 ≤ L) (U k : ℕ) :
    HasSum (fun j => P L U (k + j) * P L U j)
      (F (a (L := L) (U := U)) param (k : ℤ)) := by
  have hnonneg (r : ℕ) (u : Label L U → ℕ) :
      0 ≤ if amount u = r then wt u else 0 := by
    split <;> [exact wt_nonneg _; exact le_rfl]
  have hw := summable_weight (t := param (L := L) (U := U))
    (fun i => (param_pos i).le) (param_lt hL)
  have hf := summable_restrict hw (fun z => value a z = (k : ℤ))
  have hs := (signs L U).hasSum_iff.mpr hf.hasSum
  refine (hs.tsum_fiberwise (fun z => amount z.2)).congr_fun fun j => ?_
  have hp := hasSum_pair (P_summable hL (U := U) (k+j)).hasSum
    (P_summable hL (U := U) j).hasSum (hnonneg _) (hnonneg _)
  refine hp.tsum_eq.symm.trans ?_
  rw [_root_.tsum_subtype]
  refine tsum_congr fun z => ?_
  by_cases hz : amount z.2 = j
  · have he : (amount z.1 : ℤ) - amount z.2 = (k : ℤ) ↔ amount z.1 = k + j := by omega
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, he,
      Function.comp_apply, signs_value, signs_weight, ite_mul, zero_mul]
    simp [hz]
  · simp [Set.indicator, hz]

theorem F_upper (hl : 1 < L) (hL : L ≤ U) (hu : 2 * U ≤ L ^ 2)
    {k : ℕ} (hk : 0 < k) :
    F (a (L := L) (U := U)) param (k : ℤ) ≤ 2 / (L : ℝ) * (U / (L : ℝ)) := by
  refine hasSum_le (fun j => ?_) (autocorr hl.le U k)
    ((P_hasSum hl.le hL).mul_left (2 / (L : ℝ)))
  exact mul_le_mul_of_nonneg_right (P_upper hl hL hu (by omega)) (P_nonneg ..)

theorem F0_upper (hl : 1 < L) (hL : L ≤ U) (hu : 2 * U ≤ L ^ 2) :
    F (a (L := L) (U := U)) param 0 ≤ 2 := by
  have hf := autocorr hl.le U 0
  simp only [Nat.cast_zero, zero_add] at hf
  rw [← hf.tsum_eq, hf.summable.tsum_eq_add_tsum_ite 0, P_zero, mul_one]
  have hh : (∑' j, if j = 0 then 0 else P L U j * P L U j) ≤
      2 / (L : ℝ) * ((U : ℝ) / L) := by
    have hn (j : ℕ) : 0 ≤ if j = 0 then 0 else P L U j * P L U j := by
      split <;> [exact le_rfl; exact mul_self_nonneg _]
    have hle (j : ℕ) : (if j = 0 then 0 else P L U j * P L U j) ≤
        2 / (L : ℝ) * P L U j := by
      split
      · exact mul_nonneg (by positivity) (P_nonneg ..)
      next h => exact mul_le_mul_of_nonneg_right (P_upper hl hL hu (by omega)) (P_nonneg ..)
    have hsum := (P_hasSum hl.le hL).mul_left (2 / (L : ℝ))
    exact hasSum_le hle (Summable.of_nonneg_of_le hn hle hsum.summable).hasSum hsum
  have htwo : 2 / (L : ℝ) * ((U : ℝ) / L) ≤ 1 := by
    field_simp
    exact_mod_cast hu
  linarith

theorem P_shift (hL : 1 ≤ L) (i : Label L U) (k r : ℕ) :
    param i ^ r * P L U k ≤ P L U (k + i.val * r) := by
  rw [P, ← tsum_mul_left, P]
  refine Summable.tsum_le_tsum_of_inj (shift i r) (fun _ _ h => add_right_cancel h)
    (fun u _ => by split <;> [exact wt_nonneg _; exact le_rfl]) ?_
    ((P_summable hL _).mul_left _) (P_summable hL _)
  intro u
  simp [amount_shift, wt_shift, mul_comm]

theorem F_band (hl : 1 ≤ L) {N k r : ℕ} (hN : L < N) (hu : 3*N ≤ U) (hk : k ≤ N) :
    (N : ℝ) * ((N : ℝ)⁻¹ ^ r * (1 / (2 * L + 1 : ℝ)) * (1 / (2 * L + 1 : ℝ))) ≤
    F (a (L := L) (U := U)) param ((k + N*r : ℕ) : ℤ) := by
  let i : Label L U := ⟨N, mem_Ioc.mpr ⟨hN, by omega⟩⟩
  have hf := autocorr hl U (k + N*r)
  rw [← hf.tsum_eq]
  have hc : #(Ioc N (2*N)) = N := by rw [Nat.card_Ioc]; omega
  refine le_trans ?_ (hf.summable.sum_le_tsum (Ioc N (2*N))
    (fun j _ => mul_nonneg (P_nonneg ..) (P_nonneg ..)))
  let w := (N : ℝ)⁻¹ ^ r * (1 / (2 * L + 1 : ℝ)) * (1 / (2 * L + 1 : ℝ))
  have he : (∑ _ ∈ Ioc N (2*N), w) = (N : ℝ) * w := by rw [sum_const, hc, nsmul_eq_mul]
  change (N : ℝ) * w ≤ _
  rw [← he]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_Ioc.mp hj
  have hs := P_shift hl i (k + j) r
  change (N : ℝ)⁻¹ ^ r * P L U (k + j) ≤ P L U (k + j + N*r) at hs
  rw [add_right_comm] at hs
  exact mul_le_mul ((mul_le_mul_of_nonneg_left
    (P_lower hl (k := k+j) (U := U) (by omega) (by omega)) (by positivity)).trans hs)
    (P_lower hl (by omega) (by omega)) (by positivity) (P_nonneg ..)

end Unity.HeightUpper.Harmonic
end
