import UniformCount.FiniteEntropyDefs
import UniformCount.EntropyScore

/-!
Compute Shannon entropy from fibre sizes for a uniform finite sample.
The ambient sample and observation types can be infinite.
-/

open MeasureTheory ProbabilityTheory Function

namespace UniformCount
noncomputable section
open scoped Classical ENNReal

variable {Ω α β : Type}

@[simp] theorem bitLog_zero : bitLog 0 = 0 := by simp [bitLog]

@[simp] theorem bitLog_one : bitLog 1 = 0 := by simp [bitLog]

theorem bitLog_mono {m n : ℕ} (h : m ≤ n) : bitLog m ≤ bitLog n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hl.le
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · simp [hm, hn]
    simp only [hm, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem bitLog_nonneg (n : ℕ) : 0 ≤ bitLog n := by
  simpa only [bitLog_zero] using bitLog_mono (Nat.zero_le n)

@[simp] theorem ent_empty (x : Ω → α) : ent ∅ x = 0 := by simp [ent, mean]

/-- The fibre formula agrees with PFR Shannon entropy divided by log 2. -/
theorem ent_eq_entropy {s : Finset Ω} (hs : s.Nonempty) (x : Ω → α)
    [MeasurableSpace ↥s] [MeasurableSingletonClass ↥s]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ent s x = H[fun w : ↥s => x w.val; FairSum.unif ↥s] / Real.log 2 := by
  let _ : Nonempty ↥s := hs.to_subtype
  let X : ↥s → α := fun w => x w.val
  let F : α → Finset Ω := fun a => s.filter (fun w => x w = a)
  let μ := FairSum.unif ↥s
  have hX : Measurable X := measurable_of_countable _
  have hμ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hsupport : (μ.map X) (↑(s.image x) : Set α)ᶜ = 0 := by
    rw [Measure.map_apply hX (s.image x).measurableSet.compl]
    have he : X ⁻¹' (↑(s.image x) : Set α)ᶜ = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Set.notMem_empty,
        iff_false, not_not]
      exact Finset.mem_image_of_mem x w.property
    rw [he, measure_empty]
  have hprob (a : α) : (μ.map X).real {a} = ((F a).card : ℝ) / s.card := by
    have he : X ⁻¹' {a} = (↑(s.attach.filter (fun w => x w.val = a)) : Set ↥s) := by
      ext w
      simp [X]
    unfold μ
    rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton _), he,
      FairSum.unif, uniformOn_univ, Measure.count_apply_finset,
      Finset.filter_attach (fun w => x w = a), Finset.card_map, Finset.card_attach,
      Fintype.card_coe, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  let L : α → ℝ := fun a => (Real.log s.card - Real.log (F a).card) / s.card
  have he : H[X; μ] = ∑ w ∈ s, L (x w) := by
    rw [entropy_eq_sum_finset hsupport, ← Finset.sum_fiberwise_of_maps_to'
      (s := s) (t := s.image x) (g := x) (fun i hi => Finset.mem_image_of_mem x hi) L]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have hp : (F a).Nonempty := by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    have ha0 : ((F a).card : ℝ) ≠ 0 := by exact_mod_cast hp.card_pos.ne'
    rw [hprob, Real.negMulLog, Real.log_div ha0 hs0, Finset.sum_const, nsmul_eq_mul]
    change _ = ((F a).card : ℝ) * ((Real.log s.card - Real.log (F a).card) / s.card)
    ring
  change ent s x = H[X; μ] / Real.log 2
  rw [he]
  unfold ent mean bitLog L
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change _ = ((s.card : ℝ) * Real.log s.card -
    ∑ w ∈ s, Real.log (cell s x w).card) / s.card / Real.log 2
  rw [sub_div, mul_div_cancel_left₀ _ hs0]
  ring

theorem entropyScore_bag_eq_ent {ι : Type} (t : Finset ι) (v : ι → ℂ) :
    entropyScore.H (bag t v) = ent t.powerset (fun u => ∑ i ∈ u, v i) := by
  let _ : MeasurableSpace ↥t.powerset := ⊤
  have ht : t.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  rw [ent_eq_entropy ht]
  exact congrArg (· / Real.log 2) (FairSum.represents_bag t v).entropy

theorem ent_nonneg (s : Finset Ω) (x : Ω → α) : 0 ≤ ent s x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let _ : MeasurableSpace ↥s := ⊤
  let _ : MeasurableSpace α := ⊤
  rw [ent_eq_entropy hs]
  exact div_nonneg (entropy_nonneg _ _) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem ent_le_bitLog_image (s : Finset Ω) (x : Ω → α) :
    ent s x ≤ bitLog (s.image x).card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let _ : MeasurableSpace ↥s := ⊤
  let _ : MeasurableSpace α := ⊤
  rw [ent_eq_entropy hs, bitLog]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact entropy_le_log_card_of_mem (measurable_of_countable _)
    (Filter.Eventually.of_forall fun w => Finset.mem_image_of_mem x w.property)

theorem ent_le_bitLog_card (s : Finset Ω) (x : Ω → α) : ent s x ≤ bitLog s.card :=
  (ent_le_bitLog_image s x).trans (bitLog_mono Finset.card_image_le)

theorem ent_pair_le_add (s : Finset Ω) (x : Ω → α) (y : Ω → β) :
    ent s (fun w => (x w, y w)) ≤ ent s x + ent s y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let _ : MeasurableSpace ↥s := ⊤
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : FiniteRange (fun w : ↥s => x w.val) := ⟨Set.finite_range _⟩
  have : FiniteRange (fun w : ↥s => y w.val) := ⟨Set.finite_range _⟩
  rw [ent_eq_entropy hs, ent_eq_entropy hs, ent_eq_entropy hs, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact entropy_pair_le_add (measurable_of_countable (fun w : ↥s => x w.val))
    (measurable_of_countable (fun w : ↥s => y w.val)) _

theorem cond_le_ent (s : Finset Ω) (x : Ω → α) (z : Ω → β) :
    cond s x z ≤ ent s x :=
  sub_le_iff_le_add.mpr (ent_pair_le_add s x z)

end
end UniformCount
