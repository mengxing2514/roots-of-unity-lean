import UniformCount.EntropyLevelsStep
import UniformCount.EntropyLevelsBSG

/-! Conditional doubling and the layer inequality (3). -/
noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial
open LocalPFR

variable {Ω ι R K S G : Type}

section Local

variable [Fintype R] (row : Ω → ι → R) (s : Finset Ω)

/-- XOR of two independent bits on each hidden row is again a fresh bit. -/
theorem ent_Y_add_X :
    ent (sample R s) (Y row + X row) = ent (sample R s) (X row) := by
  let e : Scene Ω R → Scene Ω R := fun p => (p.1, p.2.2 + p.2.1, p.2.2)
  have he : Function.Involutive e := by
    intro w
    simp only [e, ← add_assoc, ZModModule.add_self, zero_add]
  have hm : ∀ p ∈ sample R s, e p ∈ sample R s := by simp [e]
  exact ent_involution e he hm (X row)

/-- A second mask at the next posterior is exactly the second draw at
the current posterior, conditional on its first expanded mask. -/
theorem post_growth_cell (w : Scene Ω R) :
    maskGrowth (liftRow row) (post row s (w.1, w.2.1)) =
      doubling (cell (sample R s) (X row) w) (Y row) := by
  let e := Equiv.prodAssoc Ω (R → Bit) (R → Bit)
  have he : ∀ p, p ∈ single R (post row s (w.1, w.2.1)) ↔
      e p ∈ cell (sample R s) (X row) w := by
    intro p
    simp only [single, post, mem_product, mem_univ, and_true, mem_cell,
      mem_sample, e, Equiv.prodAssoc_apply]
    rfl
  exact doubling_equiv e he (Y row)

theorem post_growth_mean :
    mean (single R s) (fun p => maskGrowth (liftRow row) (post row s p)) =
      mean (sample R s) (fun w => doubling (cell (sample R s) (X row) w) (Y row)) := by
  simp_rw [← post_growth_cell row s]
  unfold single sample
  simp only [mean_product, mean_const univ_nonempty]

theorem post_growth_le [Fintype Ω] [Fintype ι] :
    mean (single R s) (fun p => maskGrowth (liftRow row) (post row s p)) ≤
      3 * maskInfo row s := by
  have h := finite_bsg (sample R s) (X row) (Y row) (ent_Y row s id) (ent_Y_add_X row s)
  have hx : ent (sample R s) (X row) = maskEnt row s := ent_X_single row s id
  rw [hx] at h
  rw [post_growth_mean]
  exact h

end Local

variable [Fintype K] [Fintype S] [Fintype G] [Mul G]

/-- Averaged local self doubling at the next level is controlled by
the mutual information at the preceding level. -/
theorem levelGrowth_succ_le (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    levelGrowth R a z (j+1) ≤ 3 * levelInfo R a z j := by
  rw [levelGrowth, mean_next_prior a z j (maskGrowth (liftRow (src a))) (maskGrowth (src a))
    (fun _ _ h => maskGrowth_equiv _ h (src a)), levelInfo, ← mean_const_mul]
  exact mean_mono fun _ _ => post_growth_le _ _

/-- Inequality (3) with index j+1, valid for every j starting at zero. -/
theorem levelK_succ_le (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    levelK R a z (j+1) ≤ slotCount R K *
      (3 * (rate R a z j - rate R a z (j+1)) +
        (rate R a z (j+1) - rate R a z (j+2))) := by
  rw [levelK_eq]
  linarith [levelGrowth_succ_le R a z j, rate_drop R a z j, rate_drop R a z (j+1)]

end UniformCount.Trial
