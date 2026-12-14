import UniformCount.EntropyScoreGroup

/-!
The entropy of independent binary subset sums satisfies `BitScore`.
It is also at most the binary logarithm of the number of distinct sums.
-/

open MeasureTheory ProbabilityTheory Function

namespace UniformCount
noncomputable section

namespace FairSum

theorem nats_mono {A B : Multiset ℂ} (h : A ≤ B) : nats A ≤ nats B := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h
  clear h
  induction C using Multiset.induction_on with
  | empty => simp
  | cons v C ih =>
    rw [Multiset.add_cons]
    exact ih.trans (bounds _ v 0).1

theorem gain_anti (v : ℂ) {A B : Multiset ℂ} (h : A ≤ B) :
    nats (v ::ₘ B) - nats B ≤ nats (v ::ₘ A) - nats A := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h
  clear h
  induction C using Multiset.induction_on with
  | empty => simp
  | cons w C ih =>
    rw [Multiset.add_cons]
    exact (bounds _ v w).2.2.trans ih

theorem nats_bag_eq {ι : Type} (s : Finset ι) (v : ι → ℂ) (hi : IndependentSums s v) :
    nats (bag s v) = (s.card : ℝ) * Real.log 2 := by
  let _ : MeasurableSpace ↥s.powerset := ⊤
  let _ : Nonempty ↥s.powerset := ⟨⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩
  let f : ↥s.powerset → ℂ := fun t => ∑ i ∈ t.val, v i
  have hinj : Injective f := by
    intro t u h
    exact Subtype.ext (hi _ _ (Finset.mem_powerset.mp t.property)
      (Finset.mem_powerset.mp u.property) h)
  have hu : H[id; unif ↥s.powerset] = Real.log (Fintype.card ↥s.powerset) := by
    apply (entropy_eq_log_card measurable_id _).mpr
    intro x
    rw [Measure.map_id, measure_univ, unif, uniformOn_univ, Measure.count_singleton]
  rw [(represents_bag s v).entropy]
  change H[f ∘ id; unif ↥s.powerset] = _
  rw [entropy_comp_of_injective _ measurable_id f hinj, hu, Fintype.card_coe,
    Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem nats_bag_le {ι : Type} (s : Finset ι) (v : ι → ℂ) :
    nats (bag s v) ≤ Real.log ((s.powerset.image (fun t => ∑ i ∈ t, v i)).card : ℝ) := by
  let _ : MeasurableSpace ↥s.powerset := ⊤
  let T := s.powerset.image (fun t => ∑ i ∈ t, v i)
  let Y : ↥s.powerset → ↥T := fun t =>
    ⟨∑ i ∈ t.val, v i, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
  rw [(represents_bag s v).entropy]
  change H[Subtype.val ∘ Y; unif ↥s.powerset] ≤ Real.log (T.card : ℝ)
  rw [entropy_comp_of_injective _ (measurable_of_countable Y) _ Subtype.val_injective]
  simpa only [Fintype.card_coe] using entropy_le_log_card Y (unif ↥s.powerset)

end FairSum

open FairSum

private theorem logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- The Shannon entropy, in bits, of the sum of the selected occurrences. -/
def entropyScore : BitScore where
  H A := nats A / Real.log 2
  empty := by rw [nats_zero, zero_div]
  mono h := div_le_div_of_nonneg_right (nats_mono h) logTwoPos.le
  step v A := by
    rw [← sub_div, div_le_iff₀ logTwoPos, one_mul]
    exact (bounds A v 0).2.1
  diminishing v := by
    intro A B h
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (gain_anti v h) logTwoPos.le
  independent s v hi := by
    rw [nats_bag_eq s v hi, mul_div_cancel_right₀ _ logTwoPos.ne']

theorem entropyScore_bag_le {ι : Type} (s : Finset ι) (v : ι → ℂ) :
    entropyScore.H (bag s v) ≤
      Real.log ((s.powerset.image (fun t => ∑ i ∈ t, v i)).card : ℝ) / Real.log 2 :=
  div_le_div_of_nonneg_right (nats_bag_le s v) logTwoPos.le

end
end UniformCount
