import UniformCount.TrialPartsBound
import UniformCount.PartCompareDefs
import UniformCount.EntropyLevelsStep

/-! The weighted partition bound at every prefix level. -/

open Finset
open scoped Classical

namespace UniformCount.Trial
noncomputable section

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G] [Mul G]
  (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ)

theorem partitionResEnt_eq_mean :
    partitionResEnt R a z j =
      mean (univ : Finset (World R K S G (Word j)))
        (fun w => ent (posterior a z w) (fun p => (partition a z w).res (next a p))) := by
  rw [partitionResEnt, ← univ_product_univ, cond_prod_fst univ_nonempty]
  apply mean_congr
  intro w _
  apply ent_congr
  intro p hp
  have he : obs a z p.1 = obs a z w := (mem_cell.mp (mem_product.mp hp).1).2
  rw [partition_congr a z he]

theorem partitionResEnt_le_levelK_160 :
    partitionResEnt R a z j ≤ 160 * levelK R a z j := by
  rw [partitionResEnt_eq_mean, levelK, ← mean_const_mul]
  exact mean_mono fun w _ => partition_res_le a z w

theorem partitionCount_abs_res_le_levelK :
    |partitionCount R a z j - newEnt R (Word j) a z| + partitionResEnt R a z j ≤
      320 * levelK R a z j := by
  have hu : partitionCount R a z j - newEnt R (Word j) a z + partitionResEnt R a z j ≤
      320 * levelK R a z j := by
    rw [partitionCount, newEnt_eq_mean, partitionResEnt_eq_mean, levelK,
      ← mean_sub, ← mean_add, ← mean_const_mul]
    exact mean_mono fun w _ => partition_card_res_le a z w
  have hl : newEnt R (Word j) a z - partitionCount R a z j + partitionResEnt R a z j ≤
      320 * levelK R a z j := by
    rw [partitionCount, newEnt_eq_mean, partitionResEnt_eq_mean, levelK,
      ← mean_sub, ← mean_add, ← mean_const_mul]
    apply mean_mono
    intro w _
    have h := (partition_bound a z w).2
    rw [abs_sub_comm] at h
    exact (add_le_add_left (le_abs_self _) _).trans h
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith only [hu, hl]

theorem levelK_nonneg_of_partition : 0 ≤ levelK R a z j := by
  have h0 : 0 ≤ partitionResEnt R a z j := cond_nonneg _ _ _
  linarith only [h0, partitionResEnt_le_levelK_160 R a z j]

theorem partitionResEnt_le_levelK :
    partitionResEnt R a z j ≤ 180 * levelK R a z j := by
  linarith only [partitionResEnt_le_levelK_160 R a z j, levelK_nonneg_of_partition R a z j]

theorem partitionCount_res_le_levelK :
    partitionCount R a z j - newEnt R (Word j) a z + partitionResEnt R a z j ≤
      360 * levelK R a z j := by
  have h := partitionCount_abs_res_le_levelK R a z j
  have hx := le_abs_self (partitionCount R a z j - newEnt R (Word j) a z)
  linarith only [h, hx, levelK_nonneg_of_partition R a z j]

end
end UniformCount.Trial
