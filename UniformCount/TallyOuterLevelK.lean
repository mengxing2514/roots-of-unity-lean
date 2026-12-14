import UniformCount.TallyOuterRoots
import UniformCount.EntropyLevelsBudget
import UniformCount.EntropyLevelsBounds

/-! Connect the actual local costs of the trial to the scalar mask interface. -/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G] [Mul G]
variable {R : Type} [Fintype R] [Nonempty R] {a : K} {z : S → K → G} {j : ℕ} {Q : ℝ}

theorem levelK_le_levelBudget (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) {j : ℕ} (hj : 1 ≤ j) :
    levelK R a z j ≤ levelBudget R a z j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [levelBudget_eq_rate]
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using levelK_succ_le R a z j

/-- It suffices to prove the mask inequality for the actual costs at the two
levels. Their upper bounds by first differences are discharged here. -/
theorem RawMask.of_levelK (hj : 1 ≤ j)
    (hc : newEnt R (Word j) a z - (Fintype.card R : ℝ) ≤
      180 * levelK R a z j + 7600 * (levelK R a z j + levelK R a z (j+1)) +
      (4 + Tally.η * j) *
        (7600 * (levelK R a z j + levelK R a z (j+1)) + 3300 * levelK R a z j +
          Q / (2 : ℝ)^j * slotCount R K) +
      4 * Tally.maskProb j * slotCount R K) :
    RawMask R a z Q j :=
  RawMask.of_le (levelK_le_levelBudget R a z hj)
    (levelK_le_levelBudget R a z (Nat.succ_pos j)) hc

theorem RawMask.of_layerK (hj : 1 ≤ j)
    (L : Tally.Layer (Fintype.card R) j Q (slotCount R K) (rate R a z j)
      (levelK R a z j) (levelK R a z (j+1))) :
    RawMask R a z Q j :=
  RawMask.of_layer (levelK_le_levelBudget R a z hj)
    (levelK_le_levelBudget R a z (Nat.succ_pos j)) L

/-- Alternative entry point for callers that provide the bundled decoding
and cost data. The trial already supplies the counting and difference estimates. -/
def anchoredExperiment_of_layers [Nonempty S] [Nonempty G] {J t : ℕ}
    (hz : Function.Injective (fun p : S × G => fun i => p.2 * z p.1 i))
    (hR : Fintype.card R = 2 ^ J)
    (hupper : Fintype.card G ≤ 2 * Fintype.card R * Fintype.card K)
    (hlayer : ∀ j, t ≤ j → j < J →
      Tally.Layer (Fintype.card R) j Q (slotCount R K) (rate R a z j)
        (levelK R a z j) (levelK R a z (j+1))) :
    Tally.AnchoredExperiment (Fintype.card K) (Fintype.card S) t Q where
  N := Fintype.card R
  J := J
  d := slotCount R K
  h := rate R a z
  K := levelK R a z
  rows_pos := Fintype.card_pos
  slots := rfl
  count := anchor_count R a z hz J hR hupper
  lower := rate_nonneg R a z
  upper := rate_le_one R a z
  anti := rate_antitone R a z
  cost_nonneg := levelK_nonneg R a z
  difference := fun j hj _ =>
    (levelK_le_levelBudget R a z hj).trans_eq (levelBudget_eq_rate R a z j)
  level := hlayer

end UniformCount.Trial
