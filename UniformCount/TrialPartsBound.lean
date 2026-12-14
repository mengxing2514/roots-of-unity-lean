import UniformCount.TrialParts
import UniformCount.TrialSwapMean
import UniformCount.LocalPFRAssembly

/-! Global conditional partition bounds assembled over the nodes of the current prefix. -/

open Finset
open scoped Classical

namespace UniformCount.Trial
noncomputable section

variable {R K S G C : Type} [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C]
  [Mul G] (a : K) (z : S → K → G)

/-- Every tag fibre is independent of its complement under the posterior. -/
theorem next_block_independent (w : World R K S G C) :
    LocalPFR.BlockIndependent (posterior a z w) (Parts.ofFun (tags a w)) (next a) := by
  intro U hu F H hF hH
  obtain ⟨i, hi⟩ := (Parts.ofFun (tags a w)).nonempty U hu
  have heq (j : R × K) : j ∈ U ↔ tags a w j = tags a w i := by
    rw [← (Parts.ofFun (tags a w)).piece_eq_iff hu, ← Parts.piece_ofFun_iff,
      (Parts.ofFun (tags a w)).piece_eq_of_mem hu hi]
  apply mean_next_independent a z w (fun c => c = tags a w i) F H
  · exact fun u v huv => hF u v fun j hj => huv j ((heq j).mp hj)
  · exact fun u v huv => hH u v fun j hj => huv j (mt (heq j).mpr hj)

/-- Both estimates hold for the canonical partition of the whole world. -/
theorem partition_bound (w : World R K S G C) :
    ent (posterior a z w) (fun p => (partition a z w).res (next a p)) ≤
      160 * LocalPFR.K (src a) (prior a z w) ∧
    |((partition a z w).parts.card : ℝ) - ent (posterior a z w) (next a)| +
      ent (posterior a z w) (fun p => (partition a z w).res (next a p)) ≤
      320 * LocalPFR.K (src a) (prior a z w) := by
  have hs : (prior a z w).Nonempty := cell_nonempty (obs a z) (mem_univ w)
  rw [LocalPFR.K_eq_singleK]
  exact LocalPFR.assembly (src a) (Parts.ofFun (tags a w)) hs (next_block_independent a z w)

theorem partition_res_le (w : World R K S G C) :
    ent (posterior a z w) (fun p => (partition a z w).res (next a p)) ≤
      160 * LocalPFR.K (src a) (prior a z w) :=
  (partition_bound a z w).1

theorem partition_card_res_le (w : World R K S G C) :
    ((partition a z w).parts.card : ℝ) - ent (posterior a z w) (next a) +
      ent (posterior a z w) (fun p => (partition a z w).res (next a p)) ≤
      320 * LocalPFR.K (src a) (prior a z w) :=
  (add_le_add_left (le_abs_self _) _).trans (partition_bound a z w).2

end
end UniformCount.Trial
