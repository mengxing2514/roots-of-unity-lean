import UniformCount.TallyBernoulli
import UniformCount.FiniteEntropyDefs

/-!
# Cross entropy for a finite sample space

Group samples into fibres of the observed value. The average ratio of a
reference mass to the observed frequency is at most one, including when
some values are absent from the sample. Applying log x ≤ x − 1 gives the
entropy inequality without any assumption of independent observed bits.
-/

noncomputable section
namespace UniformCount.Tally

open scoped Classical
open Real

variable {Ω α ι κ : Type}

private lemma density_sum [Fintype α] (s : Finset Ω) (x : Ω → α) (r : α → ℝ)
    (hr : ∀ a, 0 < r a) (hsum : ∑ a, r a = 1) :
    ∑ w ∈ s, (s.card : ℝ) * r (x w) / (cell s x w).card ≤ (s.card : ℝ) := by
  rw [← Finset.sum_fiberwise s x]
  calc
    _ ≤ ∑ y : α, (s.card : ℝ) * r y := by
      apply Finset.sum_le_sum
      intro y _
      let t := s.filter (fun w => x w = y)
      calc
        _ = ∑ _w ∈ t, (s.card : ℝ) * r y / t.card := by
          apply Finset.sum_congr rfl
          intro w hw
          have he : x w = y := (Finset.mem_filter.mp hw).2
          simp only [cell, he, t]
        _ ≤ (s.card : ℝ) * r y := by
          rw [Finset.sum_const, nsmul_eq_mul]
          by_cases ht : t.card = 0
          · simp only [ht, Nat.cast_zero, zero_mul]
            exact mul_nonneg (Nat.cast_nonneg _) (hr y).le
          · have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht
            exact le_of_eq (by field_simp)
    _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

/-- Gibbs' inequality for a statistic of equiprobable samples. -/
theorem ent_le_cross [Fintype α] (s : Finset Ω) (x : Ω → α) (r : α → ℝ)
    (hr : ∀ a, 0 < r a) (hsum : ∑ a, r a = 1) :
    ent s x ≤ mean s (fun w => -logb 2 (r (x w))) := by
  by_cases h : s = ∅
  · subst s
    simp [ent, bitLog, mean]
  have hs : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hpoint : ∀ w ∈ s, bitLog s.card - bitLog (cell s x w).card ≤
      -logb 2 (r (x w)) + ((s.card : ℝ) * r (x w) / (cell s x w).card - 1) / log 2 := by
    intro w hw
    have hc : 0 < ((cell s x w).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        (show (cell s x w).Nonempty from ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩)
    have hm := mul_pos hs (hr (x w))
    have he := log_le_sub_one_of_pos (div_pos hm hc)
    rw [log_div hm.ne' hc.ne', log_mul hs.ne' (hr (x w)).ne'] at he
    unfold bitLog logb
    rw [← sub_div, ← neg_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hl.le
    linarith only [he]
  have htotal := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at htotal
  have hres := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (density_sum s x r hr hsum)) hl.le
  unfold ent mean
  field_simp
  linarith only [htotal, hres]

variable [Fintype ι] [Fintype κ]

private def avgLength (s : Finset Ω) (ι : Type) [Fintype ι] : ℝ :=
  mean s fun _ => (Fintype.card ι : ℝ)

private lemma avg_ones_nonneg (s : Finset Ω) (x : Ω → ι → Bool) :
    0 ≤ mean s (fun w => ones (x w)) :=
  div_nonneg (Finset.sum_nonneg fun w _ => ones_nonneg (x w)) (Nat.cast_nonneg _)

private lemma avg_ones_le (s : Finset Ω) (x : Ω → ι → Bool) :
    mean s (fun w => ones (x w)) ≤ avgLength s ι :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ones_le (x w)) (Nat.cast_nonneg _)

private lemma avgLength_le (s : Finset Ω) (ι : Type) [Fintype ι] :
    avgLength s ι ≤ (Fintype.card ι : ℝ) := by
  unfold avgLength mean
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hs : s.card = 0
  · simp [hs]
  · have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
    exact le_of_eq (by field_simp)

private lemma ent_mask_cross (j : ℕ) (s : Finset Ω) (x : Ω → ι → Bool) :
    ent s x ≤ -mean s (fun w => ones (x w)) * logb 2 (maskProb j) -
      (avgLength s ι - mean s (fun w => ones (x w))) * logb 2 (1 - maskProb j) := by
  refine (ent_le_cross s x (maskMass j) (maskMass_pos j) (maskMass_sum j)).trans ?_
  apply le_of_eq
  simp only [avgLength, mean, maskMass_log, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_neg_distrib]
  ring

/-- A finite binary mask, with arbitrary dependence between all bits. -/
theorem ent_mask_le (j : ℕ) (s : Finset Ω) (x : Ω → ι → Bool)
    {d : ℝ} (hd : (Fintype.card ι : ℝ) ≤ d) :
    ent s x ≤ (4 + η * j) * mean s (fun w => ones (x w)) + 2 * d * maskProb j :=
  (ent_mask_cross j s x).trans <| mask_cross_entropy j
    (avg_ones_nonneg s x) (avg_ones_le s x) ((avgLength_le s ι).trans hd)

/-- Two masks on the same samples, with possibly different index types. -/
theorem ent_mask_step {j : ℕ} (s : Finset Ω) (x : Ω → ι → Bool) (y : Ω → κ → Bool)
    {Q d h k e : ℝ}
    (hx : (Fintype.card ι : ℝ) ≤ d) (hy : (Fintype.card κ : ℝ) ≤ d)
    (hm₁ : mean s (fun w => ones (x w)) ≤ 7600 * e)
    (hm₂ : mean s (fun w => ones (y w)) ≤ 3300 * k + Q / (2 : ℝ)^j * d)
    (hcode : d * h ≤ 180 * k + mean s (fun w => ones (x w)) + ent s x + ent s y) :
    d * h ≤ 180 * k + 7600 * e +
      (4 + η * j) * (7600 * e + 3300 * k + Q / (2 : ℝ)^j * d) + 4 * maskProb j * d := by
  refine mask_step (avg_ones_nonneg s x) (avg_ones_le s x) ((avgLength_le s ι).trans hx)
    (avg_ones_nonneg s y) (avg_ones_le s y) ((avgLength_le s κ).trans hy) hm₁ hm₂ ?_
  exact hcode.trans (add_le_add (add_le_add le_rfl (ent_mask_cross j s x)) (ent_mask_cross j s y))

end UniformCount.Tally
