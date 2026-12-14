import UniformCount.TallyOuter
import UniformCount.EntropyLevelsLocal
import UniformCount.EntropyLevelsStep
import UniformCount.RootModel

/-!
# A scalar one-step interface for the real shuffled model

The budget is written in terms of the actual conditional entropies. Any
pair of smaller node costs satisfying the two mask estimates can be used.
The raw inequality does not require a bundled layer or experiment.
-/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset Real

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G] [Mul G]

/-- The right hand side of (3), before division by the number of slots. -/
def levelBudget (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  3 * (newEnt R (Word (j-1)) a z - newEnt R (Word j) a z) +
    (newEnt R (Word j) a z - newEnt R (Word (j+1)) a z)

/-- Raw two-mask estimate for one level of the finite trial. -/
def RawMask (R : Type) [Fintype R] (a : K) (z : S → K → G) (Q : ℝ) (j : ℕ) : Prop :=
  let B := levelBudget R a z j
  let E := B + levelBudget R a z (j+1)
  let d := slotCount R K
  newEnt R (Word j) a z - (Fintype.card R : ℝ) ≤ 180 * B + 7600 * E +
    (4 + Tally.η * j) * (7600 * E + 3300 * B + Q / (2 : ℝ)^j * d) +
    4 * Tally.maskProb j * d

variable {R : Type} [Fintype R] {a : K} {z : S → K → G} {j : ℕ} {Q : ℝ}

/-- Actual node costs are allowed in place of the larger entropy budgets. -/
theorem RawMask.of_le {B B' : ℝ} (hB : B ≤ levelBudget R a z j)
    (hB' : B' ≤ levelBudget R a z (j+1))
    (hc : newEnt R (Word j) a z - (Fintype.card R : ℝ) ≤
      180 * B + 7600 * (B + B') +
      (4 + Tally.η * j) * (7600 * (B + B') + 3300 * B + Q / (2 : ℝ)^j * slotCount R K) +
      4 * Tally.maskProb j * slotCount R K) :
    RawMask R a z Q j := by
  have hpos : 0 ≤ 4 + Tally.η * j := by unfold Tally.η; positivity
  simp only [RawMask]
  linarith only [hc, hB, hB', mul_le_mul_of_nonneg_left hB hpos,
    mul_le_mul_of_nonneg_left hB' hpos]

theorem RawMask.mono {Q' : ℝ} (h : RawMask R a z Q j) (hQ : Q ≤ Q') :
    RawMask R a z Q' j := by
  have hpos : 0 ≤ 4 + Tally.η * j := by unfold Tally.η; positivity
  have hd : 0 ≤ slotCount R K := by unfold slotCount; positivity
  have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hQ (show 0 ≤ (2 : ℝ)^j by positivity)) hd) hpos
  simp only [RawMask] at h ⊢
  linarith only [h, hstep]

variable [Nonempty R]

lemma levelBudget_eq_rate (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    levelBudget R a z j = slotCount R K *
      (3 * (rate R a z (j-1) - rate R a z j) + (rate R a z j - rate R a z (j+1))) := by
  simp only [levelBudget, newEnt_eq_rate]
  ring

lemma levelBudget_nonneg (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) : 0 ≤ levelBudget R a z j := by
  rw [levelBudget_eq_rate]
  have hanti := rate_antitone R a z
  have hd : 0 ≤ slotCount R K := by unfold slotCount; positivity
  exact mul_nonneg hd (add_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (hanti (Nat.sub_le j 1))))
    (sub_nonneg.mpr (hanti (Nat.le_succ j))))

theorem RawMask.of_layer {B B' : ℝ} (hB : B ≤ levelBudget R a z j)
    (hB' : B' ≤ levelBudget R a z (j+1))
    (L : Tally.Layer (Fintype.card R) j Q (slotCount R K) (rate R a z j) B B') :
    RawMask R a z Q j := by
  apply RawMask.of_le hB hB'
  rw [newEnt_eq_rate, add_sub_cancel_left]
  exact L.step

theorem RawMask.rate_bound (h : RawMask R a z Q j) :
    slotCount R K * rate R a z j ≤
      180 * levelBudget R a z j + 7600 * (levelBudget R a z j + levelBudget R a z (j+1)) +
      (4 + Tally.η * j) * (7600 * (levelBudget R a z j + levelBudget R a z (j+1)) +
        3300 * levelBudget R a z j + Q / (2 : ℝ)^j * slotCount R K) +
      4 * Tally.maskProb j * slotCount R K := by
  simpa only [RawMask, newEnt_eq_rate, add_sub_cancel_left] using h

variable [Nonempty S] [Nonempty G]

theorem rate_sum_of_rawMask {J t : ℕ} (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t)
    (hstep : ∀ j, t ≤ j → j < J → RawMask R a z Q j) :
    ∑ j ∈ range J, rate R a z j < 750000 + 3 * t := by
  have hK : Nonempty K := ⟨a⟩
  exact Tally.sum_lt_of_mask_at ht hQ (slotCount_pos R K)
    (rate_nonneg R a z) (rate_le_one R a z) (rate_antitone R a z) (levelBudget_nonneg R a z)
    (fun j _ _ => (levelBudget_eq_rate R a z j).le)
    (fun j hj hj' => (hstep j hj hj').rate_bound)

end UniformCount.Trial
