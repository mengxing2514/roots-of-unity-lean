import UniformCount.TrialCutDefs
import UniformCount.MeanCellVariance

/-! On a mixed block, flipping a single source row turns any constant coloring
into a nonconstant coloring. Pairing the outcomes gives the factor two. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C : Type} [Fintype R]

private theorem two_values_flip (b : Bit) : 1 - b ≠ b := by
  exact (by decide : ∀ x : Bit, 1 - x ≠ x) b

private theorem one_le_twice_cut_prob (a : K) (w : World R K S G C) (t : Finset (R × K))
    (hm : ∃ i ∈ t, ∃ u ∈ t, src a w i ≠ src a w u) :
    (1 : ℝ) ≤ 2 * mean univ (fun m : R → Bit =>
      if ∃ i ∈ t, ∃ u ∈ t, next a (w,m) i ≠ next a (w,m) u then 1 else 0) := by
  obtain ⟨i, hi, u, hu, hne⟩ := hm
  let flip : (R → Bit) → (R → Bit) :=
    fun m r => if r = src a w i then 1 - m r else m r
  have hinv : Function.Involutive flip := by
    intro m
    funext r
    by_cases h : r = src a w i <;> simp [flip, h]
  let Q := fun m : R → Bit => ∃ j ∈ t, ∃ k ∈ t, next a (w,m) j ≠ next a (w,m) k
  let F := fun m : R → Bit => if Q m then (1 : ℝ) else 0
  have hpair (m : R → Bit) : (1 : ℝ) ≤ F m + F (flip m) := by
    by_cases h : Q m
    · have h0 : 0 ≤ F (flip m) := by unfold F; split <;> norm_num
      have h1 : F m = 1 := ite_eq_left h
      linarith
    · have he : m (src a w i) = m (src a w u) :=
        by_contra fun hnu => h ⟨i, hi, u, hu, hnu⟩
      have hflip : Q (flip m) := by
        refine ⟨i, hi, u, hu, ?_⟩
        change flip m (src a w i) ≠ flip m (src a w u)
        simp only [flip, ite_eq_left rfl, ite_eq_right hne.symm, he]
        exact two_values_flip _
      simp [F, h, hflip]
  have hmean : mean univ (fun _ : R → Bit => (1 : ℝ)) ≤
      mean univ (fun m => F m + F (flip m)) := mean_mono fun m _ => hpair m
  have hf : mean univ (fun m => F (flip m)) = mean univ F := mean_univ_equiv (hinv.toPerm flip) F
  rw [mean_const univ_nonempty, mean_add, hf, ← two_mul] at hmean
  exact hmean

variable [Fintype K] [Fintype S] [Fintype G] [Fintype C] [Mul G]

theorem mixed_card_le_twice_cut (a : K) (z : S → K → G) (w : World R K S G C) :
    ((mixed a z w).card : ℝ) ≤ 2 * mean univ (fun m : R → Bit =>
      (((partition a z w).cut (next a (w,m))).card : ℝ)) := by
  unfold mixed Parts.cut
  simp_rw [← Finset.sum_boole, mean_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h : ∃ i ∈ t, ∃ u ∈ t, src a w i ≠ src a w u
  · rw [ite_eq_left h]
    exact one_le_twice_cut_prob a w t h
  · rw [ite_eq_right h]
    exact mul_nonneg (by norm_num) (mean_nonneg fun _ _ => by split <;> norm_num)

theorem mixedCount_le_twice_cutCount (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    mixedCount R a z j ≤ 2 * cutCount R a z j := by
  rw [cutCount, ← univ_product_univ, mean_product, ← mean_const_mul, mixedCount]
  exact mean_mono fun w _ => mixed_card_le_twice_cut a z w

end UniformCount.Trial
