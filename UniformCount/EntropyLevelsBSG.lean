import UniformCount.EntropyLevels

/-!
The entropic Balog–Szemerédi–Gowers inequality on finite uniform samples.
At a fixed value of X, the two variables Y and Y+X differ by a translation.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace UniformCount.Trial
open LocalPFR

variable {Ω α G : Type} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]

private theorem unif_val (s : Finset Ω) : MeasurePreserving
    (Subtype.val : ↥s → Ω) (FairSum.unif ↥s) (uniformOn (↑s : Set Ω)) where
  measurable := measurable_of_countable _
  map_eq := by
    rw [FairSum.unif, map_uniformOn (measurable_of_countable _) Subtype.val_injective,
      Set.image_univ]
    congr 1
    ext
    simp

theorem ent_eq_uniformOn {s : Finset Ω} (hs : s.Nonempty) (x : Ω → α)
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ent s x = H[x; uniformOn (↑s : Set Ω)] / Real.log 2 := by
  rw [ent_eq_entropy hs, ((unif_val s).identDistrib
    (measurable_of_countable x).aemeasurable).entropy_congr]
  rfl

theorem mean_eq_integral_uniformOn {s : Finset Ω} (hs : s.Nonempty) (f : Ω → ℝ) :
    mean s f = ∫ w, f w ∂(uniformOn (↑s : Set Ω)) := by
  let _ : Nonempty ↥s := hs.to_subtype
  rw [← (unif_val s).map_eq, integral_map
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [measureReal_def, FairSum.unif, uniformOn_univ, Measure.count_singleton,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, Fintype.card_coe,
    smul_eq_mul]
  rw [← Finset.mul_sum, Finset.univ_eq_attach, Finset.sum_attach, mean]
  ring

theorem uniformOn_cond_cell (s : Finset Ω) (x : Ω → α) (w : Ω) :
    (uniformOn (↑s : Set Ω))[|x ⁻¹' {x w}] = uniformOn (↑(cell s x w) : Set Ω) := by
  unfold uniformOn
  rw [cond_cond_eq_cond_inter s.measurableSet (Set.toFinite _).measurableSet]
  congr 1
  ext u
  simp [mem_cell]

variable [AddCommGroup G] [Module (ZMod 2) G] [Finite G]

private theorem rdist_cell {s : Finset Ω} (x y : Ω → G)
    [MeasurableSpace G] [MeasurableSingletonClass G] {w : Ω} (hw : w ∈ s) :
    rdist y (y + x) ((uniformOn (↑s : Set Ω))[|x ⁻¹' {x w}])
      ((uniformOn (↑s : Set Ω))[|x ⁻¹' {x w}]) / Real.log 2 =
      doubling (cell s x w) y := by
  rw [uniformOn_cond_cell]
  let t := cell s x w
  have ht : t.Nonempty := ⟨w, cell_mem x hw⟩
  let _ : Nonempty ↥t := ht.to_subtype
  let Y : ↥t → G := fun u => y u.val
  have h₁ := (unif_val t).identDistrib (measurable_of_countable y).aemeasurable
  have h₂ := (unif_val t).identDistrib (measurable_of_countable (y + x)).aemeasurable
  have he : (y + x) ∘ (Subtype.val : ↥t → Ω) = Y + fun _ => x w := by
    funext u
    have hx : x u.val = x w := (mem_cell.mp u.property).2
    simp only [Function.comp_apply, Pi.add_apply, hx, Y]
  rw [he] at h₂
  rw [h₁.rdist_congr h₂, rdist_add_const (measurable_of_countable _)
    (measurable_of_countable _)]
  exact LocalPFR.rdist_self ht y

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- In a finite binary vector space, if X, Y and their sum have equal
entropy, the mean self doubling of Y conditioned on X is at most three
times the mutual information of X and Y. -/
theorem finite_bsg (s : Finset Ω) (x y : Ω → G)
    (hy : ent s y = ent s x) (hsum : ent s (y + x) = ent s x) :
    mean s (fun w => doubling (cell s x w) y) ≤
      3 * (2 * ent s x - ent s (fun w => (x w, y w))) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace G := ⊤
  let μ := uniformOn (↑s : Set Ω)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn s.finite_toSet hs
  let F : G → ℝ := fun a => rdist y (y + x) μ[|x ⁻¹' {a}] μ[|x ⁻¹' {a}]
  have hsum' : y + (y + x) = x := by rw [← add_assoc, ZModModule.add_self, zero_add]
  have h := ent_bsg (μ := μ) (measurable_of_countable y) (measurable_of_countable (y + x))
  rw [hsum', integral_map (measurable_of_countable x).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable, mutualInfo_def] at h
  have hm : mean s (fun w => doubling (cell s x w) y) =
      (∫ w, F (x w) ∂μ) / Real.log 2 := by
    have he := mean_eq_integral_uniformOn hs (fun w => F (x w))
    rw [← he, ← mean_div_const]
    exact mean_congr fun _ hw => (rdist_cell x y hw).symm
  have hp : ent s (fun w => (y w, (y + x) w)) = ent s (fun w => (x w, y w)) := by
    refine ent_eq_of_iff fun u _ v _ => ?_
    simp only [Prod.mk.injEq, Pi.add_apply]
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [h₁] at h₂
      exact ⟨add_left_cancel h₂, h₁⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
      exact ⟨rfl, rfl⟩
  rw [hm]
  apply le_trans (div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  simp only [sub_div, add_div, mul_div_assoc]
  simp only [ent_eq_uniformOn hs] at hp hy hsum ⊢
  unfold μ
  rw [hy, hsum, hp]
  linarith

end UniformCount.Trial
