import UniformCount.DenseExtractWeight

/-!
# A quantitative dissociated subset from binary-sum entropy

At entropy at least half a bit per coordinate the argument actually gives
a subset of size at least n/32. We also expose the requested n/4096 form.
-/

noncomputable section
namespace UniformCount.Dense

open scoped Classical
open Finset Real

/-- The weight budget for n coordinates and support at most s forces
n ≤ 32s if the image has at least half a bit per coordinate. -/
private theorem density_arithmetic {m n s : ℕ} (hm : 0 < m)
    (hbits : (n : ℝ) / 2 ≤ bitLog m)
    (hmass : (m : ℝ) * ((1 / 256 : ℝ)^s * (15 / 16 : ℝ)^n) ≤ (17 / 16 : ℝ)^n) :
    n ≤ s * 32 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hl := log_le_log (by positivity) hmass
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at hl
  have hpen : (-6 : ℝ) ≤ log (1 / 256) := by
    rw [show (1 / 256 : ℝ) = ((2 : ℝ)^8)⁻¹ by norm_num, log_inv, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have hunit : (-1 : ℝ) / 15 ≤ log (15 / 16) := by
    rw [show (15 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ by norm_num, log_inv]
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 16 / 15 by norm_num)]
  have hbox : log (17 / 16) ≤ (1 : ℝ) / 16 := by
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 17 / 16 by norm_num)]
  have htwo : (2 : ℝ) / 3 ≤ log 2 := by linarith only [log_two_gt_d9]
  unfold bitLog at hbits
  have hlow := (le_div_iff₀ (log_pos (show (1 : ℝ) < 2 by norm_num))).mp hbits
  have hreal : (n : ℝ) ≤ s * 32 := by
    linarith only [hn, hs, hl, hlow, mul_le_mul_of_nonneg_left hpen hs,
      mul_le_mul_of_nonneg_left hunit hn, mul_le_mul_of_nonneg_left hbox hn,
      mul_le_mul_of_nonneg_left htwo hn]
  exact_mod_cast hreal

/-- Entropy at least n/2 yields a dissociated subfamily of size at least n/32. -/
theorem extract_dense_32 {ι : Type} [Fintype ι] (v : ι → ℂ)
    (h : (Fintype.card ι : ℝ) / 2 ≤ ent Finset.univ (evalBits v)) :
    ∃ S : Finset ι, Fintype.card ι ≤ S.card * 32 ∧ IndependentSums S v := by
  let family := (univ : Finset ι).powerset.filter fun S => IndependentSums S v
  have hzero : IndependentSums ∅ v := by
    intro a b ha hb _
    exact Subset.antisymm (ha.trans (empty_subset b)) (hb.trans (empty_subset a))
  have hne : family.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), hzero⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card hne
  have hs : ∀ T : Finset ι, IndependentSums T v → T.card ≤ S.card := by
    intro T ht
    exact hmax T (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ht⟩)
  have hm : 0 < (univ.image (evalBits v)).card :=
    card_pos.mpr (univ_nonempty.image (evalBits v))
  have hbits := h.trans (ent_le_bitLog_image univ (evalBits v))
  exact ⟨S, density_arithmetic hm hbits (image_mass_bound v S.card hs), (mem_filter.mp hS).2⟩

theorem extract_dense {ι : Type} [Fintype ι] (v : ι → ℂ)
    (h : (Fintype.card ι : ℝ) / 2 ≤ ent Finset.univ (evalBits v)) :
    ∃ S : Finset ι, Fintype.card ι ≤ S.card * (2^12) ∧ IndependentSums S v := by
  obtain ⟨S, hcard, hS⟩ := extract_dense_32 v h
  exact ⟨S, hcard.trans (Nat.mul_le_mul_left _ (by decide : 32 ≤ 2^12)), hS⟩

end UniformCount.Dense
