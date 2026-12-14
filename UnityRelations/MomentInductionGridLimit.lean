module

public import UnityRelations.MomentInductionGridOrbit

@[expose] public section

/-! Finite truncations in both variable sets, followed by the two sums. -/
noncomputable section
namespace Unity.MomentInduction.MatrixSum
open Unity.HeavyRows Finset Filter
open scoped Classical

variable {G : Type*} [AddCommGroup G] {d : ℕ} {f : G → ℝ} {L U : ℝ}

/-- Expanding the power over a finite set of row labels gives a sum
of matrix weights, with the first column fixing the translation. -/
theorem expansion (f : G → ℝ) (Y : Finset (Fin d → G)) (X : Finset G) :
    (∑ y ∈ Y, (∑ x ∈ X, ∏ j, f (x - labels y j)) ^ (d+1)) =
      ∑ Z ∈ (Y ×ˢ Fintype.piFinset (fun _ : Fin (d+1) => X)).image matrix, weight f Z := by
  rw [sum_image matrix_injective.injOn,sum_product]
  exact sum_congr rfl fun y _ => sum_pow' X (fun x => ∏ j, f (x - labels y j)) (d+1)

theorem FiniteBound.truncation (hb : FiniteBound f (d+1) L U)
    (nf : Normal f) (hf : ∀ x, 0 < f x) (hL : 0 ≤ L)
    (hV : ∀ x, x ≠ 0 → f x ≤ Real.exp (-L))
    (Y : Finset (Fin d → G)) (hY : ∀ y ∈ Y, Sparse y) (X : Finset G) :
    (∑ y ∈ Y, (∑ x ∈ X, ∏ j, f (x - labels y j)) ^ (d+1)) ≤ U := by
  rw [expansion]
  apply hb.any_family hf
  · intro Z hZ
    obtain ⟨z,_,rfl⟩ := mem_image.mp hZ
    exact matrix_rect z
  · intro Z hZ
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hZ
    exact matrix_cost nf hf hL hV (hY z.1 (mem_product.mp hz).1)

/-- The finite estimate passes first to the full row sum for each
of finitely many column tuples, then to the sum over all such tuples. -/
theorem FiniteBound.grid_le (hb : FiniteBound f (d+1) L U)
    (nf : Normal f) (hf : ∀ x, 0 < f x) (hL : 0 ≤ L)
    (hV : ∀ x, x ≠ 0 → f x ≤ Real.exp (-L)) : grid f d ≤ U := by
  have hn (y : Fin d → G) : 0 ≤ if Sparse y then R f y ^ (d+1) else 0 := by
    split
    · exact pow_nonneg (R_nonneg nf _) _
    · exact le_rfl
  refine Real.tsum_le_of_sum_le hn fun s => ?_
  rw [← sum_filter]
  let Y := s.filter Sparse
  have hY (y) (hy : y ∈ Y) : Sparse y := (mem_filter.mp hy).2
  have hl := tendsto_finsetSum
    (f := fun y (X : Finset G) => (∑ x ∈ X, ∏ j, f (x - labels y j)) ^ (d+1))
    (a := fun y => R f y ^ (d+1)) (x := atTop) Y
    (fun y _ => (product_summable nf y).hasSum.pow (d+1))
  exact le_of_tendsto hl (Eventually.of_forall (hb.truncation nf hf hL hV Y hY))

end Unity.MomentInduction.MatrixSum
end
