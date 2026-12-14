module

public import UnityRelations.LeafSelectDefs
public import UnityRelations.LeafSelectFibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of the common large roots and the combined logarithmic loss. -/

@[expose] public section
noncomputable section
namespace Unity.LeafSelect
open Unity.LeafBook Unity.MiddleScan Finset Real
open scoped Classical

variable {α τ : Type} [Fintype τ] {H d P m r j : ℕ} {B C : ℝ}

theorem choose_record (hd : Squarefree d) (hdlog : log (d : ℝ) ≤ log 4 * P)
    (hp : H ≤ P) (hι : Fintype.card τ ≤ m)
    (L : α → τ → Row) (T : Finset α) (ht : T.Nonempty)
    (hL : ∀ x ∈ T, LeafHeavy.Valid d H m (L x)) :
    ∃ S ⊆ T, S.Nonempty ∧ ∃ R : Finset (LeafHeavy.Entry τ),
      (∀ x ∈ S, LeafHeavy.R P (L x) = R) ∧
      log (T.card : ℝ) ≤ log (S.card : ℝ) + m * log (64 * exp 2) := by
  let f := fun x => LeafHeavy.R P (L x)
  obtain ⟨S, hs, hn, R, he, hl⟩ := common T ht f
  refine ⟨S, hs, hn, R, he, hl.trans (add_le_add le_rfl ?_)⟩
  have hc : ((T.image f).card : ℝ) ≤ (64 * exp 2) ^ m := by
    refine LeafHeavy.record_family (Nat.pos_of_ne_zero hd.ne_zero) hdlog hp hι _ ?_
    intro R hR
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hR
    exact ⟨L x, hL x hx, rfl⟩
  have hpos : (0 : ℝ) < (T.image f).card := by exact_mod_cast card_pos.mpr (ht.image f)
  simpa only [Real.log_pow] using Real.log_le_log hpos hc

theorem allowance (hB : 1 ≤ B) (hC : 0 ≤ C) (hr : 1 ≤ r) (hm : 0 < m)
    {Δ : ℝ} (hd : 0 ≤ Δ) :
    ((j : ℝ) + 1) + m * log (64 * exp 2) +
      LeafTuples.K B C * (m + (Δ + 2 * ((j : ℝ) + 1) * m) / r + 1) ≤
      K' B C * (((j : ℝ) + 1) * m + Δ / r) := by
  let v := ((j : ℝ) + 1) * m
  let T := v + Δ / r
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hv : (m : ℝ) ≤ v := le_mul_of_one_le_left (by positivity) (by simp)
  have hj : (j : ℝ) + 1 ≤ v := le_mul_of_one_le_right (by positivity) hm'
  have hv' : 0 ≤ v := (Nat.cast_nonneg _).trans hv
  have hd' : 0 ≤ Δ / r := by positivity
  have ht : v ≤ T := le_add_of_nonneg_right hd'
  have hscale : (m : ℝ) + (Δ + 2 * ((j : ℝ) + 1) * m) / r + 1 ≤ 4 * T := by
    rw [mul_assoc (2 : ℝ), add_div]
    change (m : ℝ) + (Δ / r + 2 * v / r) + 1 ≤ 4 * (v + Δ / r)
    linarith only [hv, hm', hd', div_le_self (show 0 ≤ 2 * v by positivity) hr']
  change _ ≤ K' B C * T
  unfold K'
  linarith only [hj.trans ht, mul_le_mul_of_nonneg_right (hv.trans ht) log_record_nonneg,
    mul_le_mul_of_nonneg_left hscale (LeafTuples.K_nonneg hB hC)]

end Unity.LeafSelect
end
