import UniformCount.TrialDecodeDefs
import UniformCount.PartEntropyLevel
import UniformCount.PredictedAverage
import UniformCount.RotationSum

/-!
The other color never uses the same row. Before taking a rotation average,
we bound its list by the full collection of nonzero candidates from the other rows.
-/
namespace UniformCount.Trial

open scoped Classical
open Finset Packing
noncomputable section

variable {R K S G C : Type} [Nonempty R] [Fintype R] [Fintype K] [Fintype S]
  [Fintype G] [Fintype C] [Group G]
variable (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)

def rawVal (w : World R K S G C) : Finset (R × K) → ℂ :=
  blockVal (slotWeight a z ρ acoef (withRotations w (fun _ => 1)))

def nonzeroVotes (w : World R K S G C) : Finset (Finset (R × K)) :=
  (predicted a z w).filter (fun t => rawVal a z ρ acoef w t ≠ 0)

def amount (w : World R K S G C) : Finset (R × K) → ℂ :=
  blockVal (slotWeight a z ρ acoef w)

theorem amount_rotated (w : World R K S G C) (ω : R → G)
    {t : Finset (R × K)} (ht : t ∈ predicted a z w) :
    amount a z ρ acoef (withRotations w ω) t =
    rotated ρ (blockRow a w) (rawVal a z ρ acoef w) ω t := by
  have hsub := (predicted_pure ht).2
  unfold amount rotated rawVal blockVal
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : src a w i = blockRow a w t := mem_rowSlots.mp (hsub hi)
  change acoef i.2 * ρ (ω (src a w i) * z (w.1.1 (src a w i)) i.2) =
    ρ (ω (blockRow a w t)) * (acoef i.2 * ρ (1 * z (w.1.1 (src a w i)) i.2))
  rw [he, map_mul, one_mul]
  ring

theorem candidate_rows (w : World R K S G C) (r : R) :
    ((nonzeroVotes a z ρ acoef w).filter (fun t => blockRow a w t = r)).card ≤
      Fintype.card K :=
  (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (card_predicted_row a z w r)

theorem selected_in_candidates (w : World R K S G C) (ω : R → G) (c : C)
    {t : Finset (R × K)} (ht : t ∈ nodeList a z ρ acoef (withRotations w ω) c) :
    t ∈ nonzeroVotes a z ρ acoef w ∧ w.2 (blockRow a w t) = c := by
  have h := mem_filter.mp (mem_toList.mp ht)
  have hpred : t ∈ predicted a z w := h.2.1
  have hp := predicted_pure hpred
  refine ⟨mem_filter.mpr ⟨hpred, ?_⟩, ?_⟩
  · intro hn
    apply h.2.2
    change amount a z ρ acoef (withRotations w ω) t = 0
    rw [amount_rotated a z ρ acoef w ω hpred]
    simp [rotated, hn]
  · obtain ⟨i, hi⟩ := hp.1
    have hu := h.1
    simp only [Parts.inNode, mem_filter] at hu
    have eq := hu.2 i hi
    change w.2 (src a w i) = c at eq
    rwa [mem_rowSlots.mp (hp.2 hi)] at eq

theorem loss_rotated (w : World R K S G C) (ω : R → G) {t : Finset (R × K)}
    (ht : t ∈ nonzeroVotes a z ρ acoef w) :
    let s := nonzeroVotes a z ρ acoef w
    let row := blockRow a w
    loss entropyScore s row w.2 (amount a z ρ acoef (withRotations w ω)) t =
    loss entropyScore s row w.2 (rotated ρ row (rawVal a z ρ acoef w) ω) t := by
  dsimp only
  unfold loss
  rw [amount_rotated a z ρ acoef w ω (mem_filter.mp ht).1]
  have eq : background (nonzeroVotes a z ρ acoef w) (blockRow a w) w.2
      (amount a z ρ acoef (withRotations w ω)) t =
      background (nonzeroVotes a z ρ acoef w) (blockRow a w) w.2
      (rotated ρ (blockRow a w) (rawVal a z ρ acoef w) ω) t := by
    apply Multiset.map_congr rfl
    intro u hu
    rw [mem_val] at hu
    exact amount_rotated a z ρ acoef w ω (mem_filter.mp (mem_filter.mp hu).1).1
  rw [eq]

theorem selected_entropy_le (w : World R K S G C) :
    (∑ c, entropyScore.H (Multiset.ofList ((nodeList a z ρ acoef w c).map
         (amount a z ρ acoef w)))) ≤ partitionEntropy a z ρ acoef w := by
  refine sum_le_sum (fun c _ => entropyScore.mono ?_)
  unfold nodeList kept
  rw [← Multiset.map_coe, coe_toList]
  exact Multiset.map_le_map (val_le_iff.mpr (filter_subset _ _))

/-- A pointwise comparison before any of the rotations have been averaged out. -/
theorem errors_at (w : World R K S G C) (ω : R → G) (x : R → Bit) :
    errorCount a z ρ acoef (withRotations w ω, x) -
        2 * partitionEntropy a z ρ acoef (withRotations w ω) ≤
      ∑ t ∈ nonzeroVotes a z ρ acoef w, loss entropyScore (nonzeroVotes a z ρ acoef w)
        (blockRow a w) w.2 (rotated ρ (blockRow a w) (rawVal a z ρ acoef w) ω) t := by
  have e := mistakes_pointwise entropyScore (nonzeroVotes a z ρ acoef w) (blockRow a w) w.2
    (amount a z ρ acoef (withRotations w ω)) (bColor x)
    (nodeList a z ρ acoef (withRotations w ω)) (fun c => nodup_toList _)
    (fun c _ h => selected_in_candidates a z ρ acoef w ω c h)
  refine sub_le_iff_le_add'.mpr (e.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (selected_entropy_le a z ρ acoef _) (by norm_num)
  · exact le_of_eq (sum_congr rfl fun t ht => loss_rotated a z ρ acoef w ω ht)

end
end UniformCount.Trial
