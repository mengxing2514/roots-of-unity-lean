import UniformCount.TrialLocalRotate
import UniformCount.MeanCellVariance

/-! Replacing all independent rotations or all row prefixes by fresh uniform
coordinates leaves the mean over the entire trial unchanged. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C : Type} [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C]

theorem mean_withRotations [Nonempty G] (F : World R K S G C → ℝ) :
    mean univ (fun w : World R K S G C =>
      mean univ (fun ω : R → G => F (withRotations w ω))) = mean univ F := by
  let swap := fun p : World R K S G C × (R → G) => (withRotations p.1 p.2, p.1.1.2.1)
  have hinv : Function.Involutive swap := fun _ => rfl
  have h := mean_univ_equiv (hinv.toPerm swap) (fun p => F p.1)
  rw [← univ_product_univ, mean_product, mean_product] at h
  simp only [mean_const univ_nonempty] at h
  exact h

theorem mean_withPrefix [Nonempty C] (F : World R K S G C → ℝ) :
    mean univ (fun w : World R K S G C =>
      mean univ (fun p : R → C => F (w.1, p))) = mean univ F := by
  let swap := fun q : World R K S G C × (R → C) => ((q.1.1, q.2), q.1.2)
  have hinv : Function.Involutive swap := fun _ => rfl
  have h := mean_univ_equiv (hinv.toPerm swap) (fun p => F p.1)
  rw [← univ_product_univ, mean_product, mean_product] at h
  simp only [mean_const univ_nonempty] at h
  exact h

theorem mean_prefix_rotations [Nonempty G] [Nonempty C] (F : World R K S G C → ℝ) :
    mean univ (fun w : World R K S G C => mean univ (fun p : R → C =>
      mean univ (fun ω : R → G => F ((w.1.1, ω, w.1.2.2), p)))) = mean univ F := by
  exact (mean_withPrefix (fun w : World R K S G C =>
    mean univ (fun ω : R → G => F (withRotations w ω)))).trans (mean_withRotations F)

end UniformCount.Trial
