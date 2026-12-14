module

public import UnityRelations.LeafEnergyDyadic
public import UnityRelations.LeafEnergyPiece
public import UnityRelations.LeafEnergyTranslate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concentration of a sample with many coincident sums

A dyadic scale with little loss in the collision probability gives a
dense graph of popular sums, even when the sample has repetitions.
The small difference set extracted from that graph supplies a rational
affine space. An average over all but one summand transfers the mass
back to the original sample.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset Real
open scoped Classical

private theorem estimates {s : ℝ} (hs : 0 ≤ s) :
    (40 / log 2) * log ((16 * exp s)^30) ≤ C * (s + 1) ∧
      (16 * exp s)^543 ≤ exp (C * (s + 1)) := by
  have hl : log (16 * exp s) ≤ 15 + s := by
    rw [log_mul (by norm_num) (exp_pos s).ne', log_exp]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
  constructor
  · rw [log_pow, div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < log 2 by linarith [log_two_gt_d9])).mpr
    have hhalf : (1 : ℝ) / 2 ≤ log 2 := by linarith [log_two_gt_d9]
    apply le_trans _ (mul_le_mul_of_nonneg_left hhalf
      (show 0 ≤ C * (s + 1) from mul_nonneg C_pos.le (by positivity)))
    norm_num [C]
    linarith only [hs, hl]
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    norm_num [C]
    linarith only [hs, hl]

theorem concentration {V α : Type*} [AddCommGroup V] [Module ℚ V]
    [Fintype α] [Nonempty α] (x : α → V) {r : ℕ} {D : ℝ}
    (hr : 1 ≤ r) (hD : 0 ≤ D) (h : exp (-D) ≤ collision x (2^r)) :
    ∃ (c : V) (W : Submodule ℚ V), Module.Finite ℚ W ∧
      (Module.finrank ℚ W : ℝ) ≤ C * (D / r + 1) ∧
      exp (-(C * (D / r + 1))) * Fintype.card α ≤
        ((univ.filter (fun i => x i - c ∈ W)).card : ℝ) := by
  have hs : 0 ≤ D / r := div_nonneg hD (by positivity)
  have hk : 16 ≤ 16 * exp (D / r) := by
    linarith only [Real.one_le_exp_iff.mpr hs]
  obtain ⟨q, hq, hc⟩ := dyadic x hr h
  obtain ⟨c, W, hw, hd, hm⟩ := piece (draw x q) hk hc
  obtain ⟨c', hm'⟩ := translate x hq c W hm
  obtain ⟨h₁, h₂⟩ := estimates hs
  refine ⟨c', W, hw, hd.trans h₁, ?_⟩
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact hm'.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

end Unity.LeafEnergy
end
