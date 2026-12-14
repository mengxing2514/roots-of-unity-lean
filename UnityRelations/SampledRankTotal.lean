module

public import UnityRelations.SampledRank
public import UnityRelations.SampledRankSeries
public import UnityRelations.SampledBasis
public import UnityRelations.IsotropicMinorDefs

@[expose] public section

/-!
# Total missing dimension up to any cutoff

The dimension charged at each stage of basis selection is exactly the
rank of the corresponding sample. We bound the first T+1 deficits by
the number of columns. The average deficit then decays quadratically.
-/
noncomputable section
namespace Unity.SampledRank
open Unity.ProgressionVariance Unity.SampledBasis Unity.IsotropicMinor Finset

variable {m : ℕ} {ι : Type*} [Fintype ι]

theorem dim_eq_rank (v : ZMod m → ι → ℂ) (T : ℕ) (A B C : ZMod m) :
    SampledBasis.dim (raw v A B C) T = (sample v T A B C).rank := by
  have h : raw v A B C '' (box T : Set Grid) = Set.range (sample v T A B C).row := by
    ext x
    constructor
    · rintro ⟨jk,hjk,rfl⟩
      obtain ⟨hj,hk⟩ := mem_box.mp hjk
      exact ⟨(⟨jk.1,hj⟩,⟨jk.2,hk⟩),rfl⟩
    · rintro ⟨jk,rfl⟩
      exact ⟨(jk.1.val,jk.2.val),mem_box.mpr ⟨jk.1.isLt,jk.2.isLt⟩,rfl⟩
  rw [SampledBasis.dim,h,Matrix.rank_eq_finrank_span_row]

variable [NeZero m]

theorem total_eq (v : ZMod m → ι → ℂ) (K : ℕ) :
    (∑ B, ∑ C, ∑ A, if Good B C then (total (raw v A B C) K : ℝ) else 0) =
      ∑ j ∈ range K, deficit v j := by
  change goodSum (fun A B C => (total (raw v A B C) K : ℝ)) = _
  simp only [total,Fintype.card_prod,Fintype.card_fin,dim_eq_rank,Nat.cast_sum,goodSum_sum]
  rfl

theorem deficit_nonneg (v : ZMod m → ι → ℂ) (T : ℕ) : 0 ≤ deficit v T := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split <;> positivity

theorem deficit_trivial (v : ZMod m → ι → ℂ) (T : ℕ) :
    deficit v T ≤ (m : ℝ)^3 * (3 * (Fintype.card ι : ℝ)) := by
  change goodSum (fun A B C => ((3 * Fintype.card ι -
    (sample v T A B C).rank : ℕ) : ℝ)) ≤ _
  refine le_trans (goodSum_mono ?_) (goodSum_const_le m (by positivity))
  intro A B C
  exact_mod_cast Nat.sub_le (3 * Fintype.card ι) (sample v T A B C).rank

private theorem scale_sq {ρ R r t : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hs : ρ * R ≤ t^2) : ρ * r^2 ≤ R * t^2 := by
  have hp := hr.trans hR
  rcases le_total ρ 0 with hρ | hρ
  · exact (mul_nonpos_of_nonpos_of_nonneg hρ (sq_nonneg r)).trans (by positivity)
  · calc
      _ ≤ ρ * R^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hR _) hρ
      _ = R * (ρ * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hp

variable [DecidableEq ι]

/-- The bound is uniform in K, the last square used for basis selection. -/
theorem total_le (v : ZMod m → ι → ℂ) (T K : ℕ) (ρ R : ℝ)
    (hT : 0 < T) (hR : (Fintype.card ι : ℝ) ≤ R) (hscale : ρ * R ≤ (T : ℝ)^2)
    (hi : Isotropic v) (hr : RowBound v ρ) :
    (∑ B, ∑ C, ∑ A, if Good B C then (total (raw v A B C) K : ℝ) else 0) ≤
      2000 * (m : ℝ)^3 * R * T := by
  have hR₀ := (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _).trans hR
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ht₀ : (0 : ℝ) < T := zero_lt_one.trans_le ht
  let c := (m : ℝ)^3 * R
  have hc : 0 ≤ c := by unfold c; positivity
  have head (j : ℕ) : deficit v j ≤ 3 * c := by
    refine (deficit_trivial v j).trans ?_
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hR
      (by positivity : 0 ≤ (m : ℝ)^3)]
  have tail (j : ℕ) (hj : 0 < j) :
      deficit v j ≤ 1152 * c * (T : ℝ)^2 / (j : ℝ)^2 := by
    refine (deficit_le v j ρ hj hi hr).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    unfold c
    linarith only [mul_le_mul_of_nonneg_left
      (scale_sq (Nat.cast_nonneg _) hR hscale) (by positivity : 0 ≤ (m : ℝ)^3)]
  rw [total_eq]
  refine (sum_head_tail (deficit v) (by positivity) (deficit_nonneg v)
    head tail T K hT).trans ?_
  have he : 1152 * c * (T : ℝ)^2 / (T : ℝ) = 1152 * c * T := by field_simp
  rw [he]
  change _ ≤ 2000 * (m : ℝ)^3 * R * T
  have hm : 2000 * (m : ℝ)^3 * R * T = 2000 * c * T := by unfold c; ring
  rw [hm]
  linarith only [hc,mul_le_mul_of_nonneg_left ht hc]

end Unity.SampledRank
end
