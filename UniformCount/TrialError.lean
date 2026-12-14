import UniformCount.TrialErrorBasic
import UniformCount.TrialCut
import UniformCount.TallyOuterErrors

/-! Average of the actual second error mask over rotations and prefixes. -/

namespace UniformCount.Trial

open scoped Classical
open Finset Packing
noncomputable section

variable {R K S G C : Type} [Nonempty R] [Fintype R] [Fintype K] [Fintype S]
  [Fintype G] [Fintype C] [Group G]

variable (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)
    (hρ : ∀ g, ρ g ≠ 0) (D : Finset G) (hd : IndependentSums D ρ) (hp : 0 < D.card)

include hρ hd hp in
theorem error_rotation_mean (w : World R K S G C) (x : R → Bit) :
    mean univ (fun ω : R → G => errorCount a z ρ acoef (withRotations w ω, x) -
        2 * partitionEntropy a z ρ acoef (withRotations w ω)) ≤
      ((Fintype.card K : ℝ)^2 / D.card) * ∑ r : R, ((neighbours w.2 r).card : ℝ) := by
  refine le_trans (mean_mono fun ω _ => errors_at a z ρ acoef w ω x) ?_
  exact mean_loss_all_le entropyScore ρ hρ D hd hp (nonzeroVotes a z ρ acoef w)
    (blockRow a w) (rawVal a z ρ acoef w) w.2 (Fintype.card K)
    (candidate_rows a z ρ acoef w) (fun _ ht => (mem_filter.mp ht).2)

variable [Nonempty S]

include hρ hd hp in
theorem error_prefix_mean (R C : Type) [Fintype R] [Nonempty R] [Fintype C] [Nonempty C]
    (x : R → Bit) :
    mean univ (fun w : World R K S G C => errorCount a z ρ acoef (w, x) -
        2 * partitionEntropy a z ρ acoef w) ≤
      ((Fintype.card K : ℝ)^2 / D.card) *
      ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1) / Fintype.card C) := by
  let count (ψ : R → C) := ∑ r : R, ((neighbours ψ r).card : ℝ)
  have he : mean univ count =
      (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1) / Fintype.card C := by
    unfold mean count neighbours
    rw [sum_collision_count_eq R C, card_univ, mul_div_cancel_left₀ _ (by positivity)]
  rw [← mean_prefix_rotations, ← he, ← mean_const_mul]
  refine le_trans (b := mean univ (fun _w : World R K S G C =>
    mean univ (fun ψ => (Fintype.card K : ℝ)^2 / D.card * count ψ))) ?_
    (mean_const univ_nonempty _).le
  apply mean_mono
  intro w _
  apply mean_mono
  intro ψ _
  exact error_rotation_mean a z ρ acoef hρ D hd hp (w.1, ψ) x

include hρ hd hp in
theorem level_error_comparison (R : Type) [Fintype R] [Nonempty R] (j : ℕ) :
    levelErrorCount R a z ρ acoef j ≤
      2 * levelBlockEntropy R a z ρ acoef j +
      ((Fintype.card K : ℝ)^2 / D.card) *
      ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1) / (2 : ℝ)^j) := by
  let _ : Nonempty (Word j) := ⟨fun _ => 0⟩
  have hc : (Fintype.card (Word j) : ℝ) = (2 : ℝ)^j := by
    rw [card_word]
    norm_cast
  unfold levelErrorCount levelBlockEntropy
  let W := World R K S G (Word j)
  rw [← Finset.univ_product_univ, mean_product, mean_comm, ← sub_le_iff_le_add']
  rw [← mean_const (show (univ : Finset (R → Bit)).Nonempty from univ_nonempty)
        (2 * mean univ (partitionEntropy a z ρ acoef : W → ℝ)), ← mean_sub]
  refine le_trans (mean_mono (g := fun _ : R → Bit =>
      ((Fintype.card K : ℝ)^2 / D.card) *
        ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1) / (2 : ℝ)^j)) ?_)
      (mean_const univ_nonempty _).le
  intro x _
  have h := error_prefix_mean a z ρ acoef hρ D hd hp R (Word j) x
  rw [mean_sub, mean_const_mul, hc] at h
  exact h

theorem reduce_collision (N k d Q : ℕ) (hd : 0 < d) (hh : N * k ≤ d * Q) (j : ℕ) :
    ((k : ℝ)^2 / d) * ((N : ℝ) * ((N : ℝ) - 1) / (2 : ℝ)^j) ≤
      (Q : ℝ) / (2 : ℝ)^j * ((N : ℝ) * k) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hh' : (N : ℝ) * k ≤ d * (Q : ℝ) := by exact_mod_cast hh
  have h1 : (k : ℝ) * ((N : ℝ) - 1) ≤ (Q : ℝ) * d := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (N : ℝ) * k by positivity)
  field_simp
  nlinarith only [h2]

include hρ hd hp in
theorem actual_error_bound (R : Type) [Fintype R] [Nonempty R]
    (hz : ∀ s, ValidRow acoef (ρ ∘ z s))
    (Q : ℕ) (hQ : Fintype.card R * Fintype.card K ≤ D.card * Q) (j : ℕ) :
    levelErrorCount R a z ρ acoef j ≤ 3300 * levelK R a z j +
      (Q : ℝ) / (2 : ℝ)^j * slotCount R K := by
  refine (level_error_comparison a z ρ acoef hρ D hd hp R j).trans (add_le_add ?_
    (reduce_collision _ _ _ _ hp hQ j))
  linarith [levelBlockEntropy_le_add_cut R a z ρ acoef hz j,
    cutCount_le_levelK R a z j, levelK_nonneg R a z j]

end
end UniformCount.Trial
