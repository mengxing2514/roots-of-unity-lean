module

public import UnityRelations.RateCertBonus

@[expose] public section
noncomputable section
namespace Unity.Marked.Small

open Unity.Words Polynomial

namespace Certificate

/-! Correctness of the rounded iteration, including all higher terms
discarded before each differentiation. -/

variable {j k : Jet} {P : ℚ[X]}

theorem t_lower : Lower (decode extendedX) t := Lower.of_exact t_pos t_exact

/-- The excess over the translated indeterminate is bounded coefficientwise. -/
def State (j : Jet) (P : ℚ[X]) : Prop :=
  Lower (decode j - decode extendedX) (P.comp t - t)

theorem base : State extendedX X := by
  simp only [State, X_comp, sub_self]
  exact Lower.zero

theorem State.total (h : State j P) : Lower (decode j) (P.comp t) := by
  simpa only [sub_add_cancel] using Lower.add h t_lower

theorem State.ordinary (h : State j P) (p : ℕ) :
    State (markedUpdate extendedX j p) (update P (p - 1)) := by
  have hh := h.total
  have hgap := t_lower.gap hh h (p - 1)
  have hstep := Lower.add h (hh.diff.mul hgap)
  simp only [State, markedUpdate, decode_add, decode_mult, decode_sub,
    update, add_comp, mul_comp, pow_comp, sub_comp, X_comp, t_derivative]
  rw [add_sub_right_comm, add_sub_right_comm (P.comp t)]
  exact hstep

theorem decode_dom (h : dominates k extendedX = true) :
    decode extendedX ≤ decode k := by
  rw [dominates, decide_eq_true_eq] at h
  rw [decode, decode, h.1]
  have hs : 0 ≤ (scale : ℚ) ^ extendedX.e := by norm_num [scale, extendedX, row]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h.2.1) hs,
    div_le_div_of_nonneg_right (by exact_mod_cast h.2.2.1) hs,
    div_le_div_of_nonneg_right (by exact_mod_cast h.2.2.2) hs⟩

theorem rounded {u : Triple} (h : Lower (u - decode extendedX) (P.comp t - t))
    (hle : decode k ≤ u) (hd : dominates k extendedX = true) : State k P := by
  have he := decode_dom hd
  refine ⟨h.pos, ?_, ?_⟩
  · exact ⟨sub_nonneg.mpr he.1, sub_nonneg.mpr he.2.1, sub_nonneg.mpr he.2.2⟩
  · exact ⟨(sub_le_sub_right hle.1 _).trans h.le.1,
      (sub_le_sub_right hle.2.1 _).trans h.le.2.1,
      (sub_le_sub_right hle.2.2 _).trans h.le.2.2⟩

theorem State.step {p : ℕ} (h : State j P) (hp : p ≠ 7)
    (calcRow : nextRow true extendedX j p = k) (hd : dominates k extendedX = true) :
    State k (update P (p - 1)) := by
  apply rounded (h.ordinary p) _ hd
  rw [← calcRow]
  simp only [nextRow, beq_eq_false_iff_ne.mpr hp, Bool.and_false, Bool.false_eq_true, ite_false]
  simpa only [Int.cast_one, inv_one, one_smul] using
    floorJet_le (markedUpdate extendedX j p) (by decide : (0 : ℤ) < 1)

theorem State.seven (h : State j P)
    (calcRow : nextRow true extendedX j 7 = k) (hd : dominates k extendedX = true) :
    State k (update P 6 + 2 * bonus H₁ B₁ + 4 * bonus H₂ B₂) := by
  have ho : State (markedUpdate extendedX j 7) (update P 6) := h.ordinary 7
  have hu := Lower.add ho additions_lower
  rw [add_assoc]
  change State k (update P 6 + additions)
  rw [← add_sub_right_comm, ← add_sub_right_comm, ← add_comp] at hu
  apply rounded hu _ hd
  rw [← calcRow]
  have hh := floorJet_le (addJet (scaleJet 7 (markedUpdate extendedX j 7))
    (extraNumerator extendedX)) (by decide : (0 : ℤ) < 7)
  rw [decode_add, decode_scale, Int.cast_ofNat, smul_add,
    inv_smul_smul₀ (by norm_num : (7 : ℚ) ≠ 0)] at hh
  exact hh

private theorem advance {d p : ℕ} (h : State j P) (hd : p - 1 = d) (hp : p ≠ 7)
    (hc : nextRow true extendedX j p = k) (hn : dominates k extendedX = true) :
    State k (update P d) := hd ▸ h.step hp hc hn

/-- All displayed steps are checked on integers. This proof relates each
one to the untruncated counting polynomial at the same prime. -/
theorem final_state : State (row 126230 274008271 766198210105) finalPoly := by
  have h3 := advance base (by decide : 3 - 1 = 2) (by decide) extended_3 (by decide +kernel)
  have h5 := advance h3 (by decide : 5 - 1 = 4) (by decide) extended_5 (by decide +kernel)
  have h7 := h5.seven extended_7 (by decide +kernel)
  have h11 := advance h7 (by decide : 11 - 1 = 10) (by decide) extended_11 (by decide +kernel)
  have h13 := advance h11 (by decide : 13 - 1 = 12) (by decide) extended_13 (by decide +kernel)
  have h17 := advance h13 (by decide : 17 - 1 = 16) (by decide) extended_17 (by decide +kernel)
  have h19 := advance h17 (by decide : 19 - 1 = 18) (by decide) extended_19 (by decide +kernel)
  have h23 := advance h19 (by decide : 23 - 1 = 22) (by decide) extended_23 (by decide +kernel)
  unfold finalPoly
  exact h23

end Certificate

open Certificate

/-- The actual finite counting polynomial, without rounding, exceeds one at 20/59. -/
theorem mass_gt : 1 < finalPoly.eval (20 / 59 : ℚ) := by
  have hf := final_state.total
  have hx : 0 ≤ 20 / 59 - value extendedX := sub_nonneg.mpr certificate_59.1.le
  have he := hf.pos.at_least_constant hx
  rw [eval_comp, t, eval_add, eval_X, eval_C, sub_add_cancel] at he
  have hj := certificate_59.2.2
  rw [extended_final] at hj
  exact lt_of_lt_of_le hj (le_trans hf.le.1 he)

end Unity.Marked.Small
end
