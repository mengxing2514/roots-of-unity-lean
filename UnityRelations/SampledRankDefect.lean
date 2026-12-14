module

public import UnityRelations.SampledRankKernel

@[expose] public section

/-! A deterministic estimate of the missing dimension by the sum
of the three squared Gram errors. -/
noncomputable section
namespace Unity.SampledRank

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {w : ℝ} {x : Fin 3 × ι → ℂ} {R : κ → ι → ℂ}

private theorem first_bound
    (h : 32 * energy w R (block x 0) ≤
      1 * energy w R (block x 1) + 1 * energy w R (block x 2)) :
    24 * sqNorm (block x 0) ≤
      5/4 * sqNorm (block x 1) + 5/4 * sqNorm (block x 2) + 3/2 * penalty (err w R) x := by
  unfold penalty
  linarith only [h,(energy_bounds w R (block x 0)).1,(energy_bounds w R (block x 1)).2,
    (energy_bounds w R (block x 2)).2,sqNorm_nonneg (act (err w R) (block x 0)),
    sqNorm_nonneg (act (err w R) (block x 1)),sqNorm_nonneg (act (err w R) (block x 2))]

private theorem second_bound
    (h : 32 * energy w R (block x 1) ≤
      64 * energy w R (block x 0) + 1 * energy w R (block x 2)) :
    24 * sqNorm (block x 1) ≤
      80 * sqNorm (block x 0) + 5/4 * sqNorm (block x 2) + 12 * penalty (err w R) x := by
  unfold penalty
  linarith only [h,(energy_bounds w R (block x 0)).2,(energy_bounds w R (block x 1)).1,
    (energy_bounds w R (block x 2)).2,sqNorm_nonneg (act (err w R) (block x 0)),
    sqNorm_nonneg (act (err w R) (block x 1)),sqNorm_nonneg (act (err w R) (block x 2))]

private theorem third_bound
    (h : 32 * energy w R (block x 2) ≤
      64 * energy w R (block x 0) + 1 * energy w R (block x 1)) :
    24 * sqNorm (block x 2) ≤
      80 * sqNorm (block x 0) + 5/4 * sqNorm (block x 1) + 12 * penalty (err w R) x := by
  unfold penalty
  linarith only [h,(energy_bounds w R (block x 0)).2,(energy_bounds w R (block x 1)).2,
    (energy_bounds w R (block x 2)).1,sqNorm_nonneg (act (err w R) (block x 0)),
    sqNorm_nonneg (act (err w R) (block x 1)),sqNorm_nonneg (act (err w R) (block x 2))]

variable {m T : ℕ} {v : ZMod m → ι → ℂ} {A B C : ZMod m}

def errorMatrix (v : ZMod m → ι → ℂ) (T j k : ℕ) (A B C : ZMod m) : ι → ι → ℂ :=
  err ((m : ℝ) / (T : ℝ)^2) (square v T j k A B C)

/-- Eight times the first inequality added to the next two leaves
a positive coefficient for each of the three squared norms. -/
theorem kernel_bound (hT : 0 < T) (hx : (scaled v T A B C).mulVec x = 0) :
    sqNorm x ≤ penalty (errorMatrix v T 0 0 A B C) x +
      penalty (errorMatrix v T (8*T) 0 A B C) x +
      penalty (errorMatrix v T 0 (8*T) A B C) x := by
  have hw : 0 ≤ (m : ℝ) / (T : ℝ)^2 := by positivity
  have hl := first_bound (low_window hT hx hw)
  have hr := second_bound (right_window hT hx hw)
  have hu := third_bound (upper_window hT hx hw)
  rw [sqNorm_blocks]
  unfold errorMatrix
  linarith only [hl,hr,hu,sqNorm_nonneg (block x 0),
    sqNorm_nonneg (block x 1),sqNorm_nonneg (block x 2)]

theorem deficit_pointwise (v : ZMod m → ι → ℂ) (hT : 0 < T) (A B C : ZMod m) :
    ((3 * Fintype.card ι - (sample v T A B C).rank : ℕ) : ℝ) ≤
      32 * (frob (errorMatrix v T 0 0 A B C) + frob (errorMatrix v T (8*T) 0 A B C) +
        frob (errorMatrix v T 0 (8*T) A B C)) := by
  have hr : (scaled v T A B C).rank ≤ (sample v T A B C).rank :=
    Matrix.rank_mul_le_left _ _
  refine le_trans ?_ (rank_from_kernel (scaled v T A B C) _ _ _ (fun x hx => kernel_bound hT hx))
  exact Nat.cast_le.mpr (Nat.sub_le_sub_left hr _)

end Unity.SampledRank
end
