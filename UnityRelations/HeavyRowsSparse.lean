module

public import UnityRelations.HeavyRowsLp

@[expose] public section

noncomputable section
namespace Unity.HeavyRows

open Finset Filter
open scoped Classical

variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {d p q l : ℕ}

theorem Sparse.ne_zero {y : Fin d → G} (hy : Sparse y) : y ≠ 0 := by
  intro he
  have hem : exceptional y 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply (mem_filter.mp hi).2
    refine Fin.cases (labels_zero y) ?_ i
    intro j
    simp [he]
  have h := hy 0
  rw [hem, card_empty] at h
  exact Nat.not_lt_zero _ h

theorem grid_nonneg (hf : Normal f) (d : ℕ) : 0 ≤ grid f d :=
  sparse_nonneg hf d (d + 1)

theorem sparse_entry (hf : Normal f) {y : Fin d → G} (hy : Sparse y) :
    R f y ^ (d + 1) ≤ grid f d := by
  have h := (sparse_summable hf d (Nat.succ_pos d)).le_tsum y (fun z _ => by
    split
    · exact pow_nonneg (R_nonneg hf _) _
    · exact le_rfl)
  rw [ite_eq_left hy] at h
  exact h

/-- The sparse p-norm is bounded by the sparse q-norm for p at least q.
Every factor beyond the q-th is bounded by the q-norm of the sample. -/
theorem sparse_norm (hf : Normal f) (hp : d + 1 ≤ p) :
    sparse f d p ^ (1 / (p : ℝ)) ≤ grid f d ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
  let a := grid f d ^ (1 / ((d + 1 : ℕ) : ℝ))
  have h0 := grid_nonneg hf d
  have ha : 0 ≤ a := Real.rpow_nonneg h0 _
  have he : a ^ (d + 1) = grid f d := by
    unfold a
    rw [one_div, Real.rpow_inv_natCast_pow h0 (Nat.succ_ne_zero _)]
  have hentry (y : Fin d → G) (hy : Sparse y) : R f y ≤ a := by
    have h := Real.rpow_le_rpow (pow_nonneg (R_nonneg hf y) _) (sparse_entry hf hy)
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (d + 1)))
    rw [Real.pow_rpow_inv_natCast (R_nonneg hf y) (Nat.succ_ne_zero _)] at h
    simpa only [a, one_div] using h
  have hp' := lt_of_lt_of_le (Nat.succ_pos d) hp
  apply (root_le_iff (sparse_nonneg hf d p) ha hp').mpr
  let l := p - (d + 1)
  have hl : d + 1 + l = p := Nat.add_sub_of_le hp
  calc
    sparse f d p ≤ grid f d * a ^ l := by
      unfold grid sparse
      rw [← tsum_mul_right]
      refine Summable.tsum_le_tsum ?_ (sparse_summable hf d hp')
        ((sparse_summable hf d (Nat.succ_pos d)).mul_right _)
      intro y
      by_cases hy : Sparse y
      · simp only [ite_eq_left hy]
        calc
          _ = R f y ^ (d + 1) * R f y ^ l := by rw [← pow_add, hl]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (R_nonneg hf y) (hentry y hy) l) (pow_nonneg (R_nonneg hf y) _)
      · simp [hy]
    _ = a ^ p := by rw [← he, ← pow_add, hl]

end Unity.HeavyRows
end
