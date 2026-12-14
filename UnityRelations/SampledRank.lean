module

public import UnityRelations.SampledRankVariance

@[expose] public section

/-! A bound for the mean missing dimension in a sampled square. -/
noncomputable section
namespace Unity.SampledRank
open Unity.ProgressionVariance

variable {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem deficit_le (v : ZMod m → ι → ℂ) (T : ℕ) (ρ : ℝ) (hT : 0 < T)
    (hi : Isotropic v) (hr : RowBound v ρ) :
    deficit v T ≤ 1152 * (m : ℝ)^3 * ρ * (Fintype.card ι : ℝ)^2 / (T : ℝ)^2 := by
  have h : deficit v T ≤ goodSum (fun A B C =>
      32 * (frob (errorMatrix v T 0 0 A B C) + frob (errorMatrix v T (8*T) 0 A B C) +
        frob (errorMatrix v T 0 (8*T) A B C))) :=
    goodSum_mono (f := fun A B C =>
      ((3 * Fintype.card ι - (sample v T A B C).rank : ℕ) : ℝ)) (deficit_pointwise v hT)
  rw [goodSum_mul,goodSum_add,goodSum_add] at h
  refine (h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (error_sum_le hi hr hT 0 0) (error_sum_le hi hr hT (8*T) 0))
    (error_sum_le hi hr hT 0 (8*T))) (by norm_num))).trans_eq ?_
  ring

theorem rank_sum_le (v : ZMod m → ι → ℂ) (T : ℕ) (ρ : ℝ) (hT : 0 < T)
    (hi : Isotropic v) (hr : RowBound v ρ) :
    (∑ B, ∑ C, ∑ A, if Good B C then
      ((3 * Fintype.card ι - (sample v T A B C).rank : ℕ) : ℝ) else 0) ≤
      1152 * (m : ℝ)^3 * ρ * (Fintype.card ι : ℝ)^2 / (T : ℝ)^2 :=
  deficit_le v T ρ hT hi hr

end Unity.SampledRank
end
