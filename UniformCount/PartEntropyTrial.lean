import UniformCount.PartEntropy
import UniformCount.RootModel
import UniformCount.TrialParts

/-! The block entropy estimate on the posterior sample of the shuffled trial. -/

namespace UniformCount.Trial
noncomputable section
open scoped Classical

variable {R K S G C : Type} [Fintype R] [Fintype K] [Group G]
    (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)

/-- Each node and each selected mask collect whole original rows. -/
theorem node_mask_zero (hz : ∀ s, ValidRow acoef (ρ ∘ z s))
    (w : World R K S G C) (b : R → Bit) (c : C) :
    (∑ i ∈ Finset.univ.filter (fun i => tags a w i = c ∧ next a (w, b) i = 1),
      slotWeight a z ρ acoef w i) = 0 := by
  rw [Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := src a w) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun r _ => ?_
  change (∑ i ∈ rowSlots a w r, if tags a w i = c ∧ next a (w, b) i = 1
    then slotWeight a z ρ acoef w i else 0) = 0
  by_cases h : w.2 r = c ∧ b r = 1
  · rw [Finset.sum_ite_of_true]
    · exact (rowSlots_minimal a z ρ acoef hz w r).1
    · intro i hi
      change w.2 (src a w i) = c ∧ b (src a w i) = 1
      rw [mem_rowSlots.mp hi]
      exact h
  · refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
    change ¬(w.2 (src a w i) = c ∧ b (src a w i) = 1)
    rw [mem_rowSlots.mp hi]
    exact h

omit [Fintype R] [Fintype K] in
theorem slotWeight_of_obs {w w' : World R K S G C} (he : obs a z w = obs a z w') :
    slotWeight a z ρ acoef w = slotWeight a z ρ acoef w' := by
  have h : shuffled a z w = shuffled a z w' := congrArg Prod.fst he
  funext i
  rw [slotWeight, slotWeight, h]

variable [Fintype S] [Fintype G] [Fintype C]

/-- With the posterior fixed, the node and slot weights can both be read
from the original observation.  The new bit uses the sampled row assignment. -/
theorem prior_mask_zero (hz : ∀ s, ValidRow acoef (ρ ∘ z s))
    (w : World R K S G C) (p : World R K S G C × (R → Bit))
    (hp : p ∈ LocalPFR.single R (prior a z w)) (c : C) :
    (∑ i ∈ Finset.univ.filter (fun i => tags a w i = c ∧ next a p i = 1),
      slotWeight a z ρ acoef w i) = 0 := by
  have h : obs a z p.1 = obs a z w := (mem_cell.mp (Finset.mem_product.mp hp).1).2
  have ht : tags a p.1 = tags a w := congrArg Prod.snd h
  rw [← ht, ← slotWeight_of_obs a z ρ acoef h]
  exact node_mask_zero a z ρ acoef hz p.1 p.2 c

/-- Entropy of all current block sums, counted separately in every node. -/
def partitionEntropy (w : World R K S G C) : ℝ :=
  (partition a z w).nodeEntropy (tags a w) (slotWeight a z ρ acoef w)

theorem partitionEntropy_congr {w w' : World R K S G C} (he : obs a z w = obs a z w') :
    partitionEntropy a z ρ acoef w = partitionEntropy a z ρ acoef w' := by
  have ht : tags a w = tags a w' := congrArg Prod.snd he
  rw [partitionEntropy, partitionEntropy, partition_congr a z he, ht, slotWeight_of_obs a z ρ acoef he]

theorem partitionEntropy_bound (hz : ∀ s, ValidRow acoef (ρ ∘ z s)) (w : World R K S G C) :
    partitionEntropy a z ρ acoef w ≤
      3 * (((partition a z w).parts.card : ℝ) -
        cond (LocalPFR.single R (prior a z w)) (next a)
          (fun p => (partition a z w).res (next a p))) +
      mean (LocalPFR.single R (prior a z w))
        (fun p => (((partition a z w).cut (next a p)).card : ℝ)) := by
  have hs : (LocalPFR.single R (prior a z w)).Nonempty := by
    refine ⟨(w, 0), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
    exact cell_mem _ (Finset.mem_univ _)
  exact (partition a z w).node_entropy_bound _ hs (tags a w) (partition_fits a z w) (next a)
    (slotWeight a z ρ acoef w) (prior_mask_zero a z ρ acoef hz w)

end
end UniformCount.Trial
