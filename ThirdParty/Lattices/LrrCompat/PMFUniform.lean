/-
Copyright (c) 2024 Josha Dekker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josha Dekker, Devon Tuma, Kexing Ying
-/
module
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

/-! Compatibility port: the old PMF uniform constructions from mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612. Names are prefixed to avoid the
4.36 measure-valued names. The distributions are unchanged. -/
namespace PMF

variable {α : Type*}

open scoped NNReal ENNReal Finset

noncomputable section

section UniformOfFinset

/-- Uniform distribution taking the same non-zero probability on the nonempty finset `s` -/
def legacyUniformOfFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine ofFinset (fun a => if a ∈ s then s.card⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ≥0∞) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.nonempty_iff_ne_empty.1 hs
    exact ENNReal.mul_inv_cancel this <| ENNReal.natCast_ne_top s.card
  · exact fun x hx => by simp only [hx, ite_false]

variable {s : Finset α} (hs : s.Nonempty) {a : α}

open scoped Classical in
@[simp]
theorem legacyUniformOfFinset_apply (a : α) :
    legacyUniformOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

theorem legacyUniformOfFinset_apply_of_mem (ha : a ∈ s) : legacyUniformOfFinset s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  simp [ha]

theorem legacyUniformOfFinset_apply_of_notMem (ha : a ∉ s) : legacyUniformOfFinset s hs a = 0 := by simp [ha]

@[simp]
theorem support_legacyUniformOfFinset : (legacyUniformOfFinset s hs).support = s := by
  ext a
  simp [mem_support_iff]

theorem mem_support_legacyUniformOfFinset_iff (a : α) : a ∈ (legacyUniformOfFinset s hs).support ↔ a ∈ s := by
  simp

section Measure

variable (t : Set α)

open scoped Classical in
@[simp]
theorem toOuterMeasure_legacyUniformOfFinset_apply :
    (legacyUniformOfFinset s hs).toOuterMeasure t = #{x ∈ s | x ∈ t} / #s :=
  calc
    (legacyUniformOfFinset s hs).toOuterMeasure t = ∑' x, if x ∈ t then legacyUniformOfFinset s hs x else 0 :=
      toOuterMeasure_apply (legacyUniformOfFinset s hs) t
    _ = ∑' x, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_congr fun x => by simp_rw [legacyUniformOfFinset_apply, ← ite_and, and_comm]
    _ = ∑ x ∈ s with x ∈ t, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_eq_sum fun _ hx => ite_eq_right fun h => hx (Finset.mem_filter.2 h)
    _ = ∑ x ∈ s with x ∈ t, (#s : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun x hx => by
        have : x ∈ s ∧ x ∈ t := by simpa using hx
        simp only [this, and_self_iff, ite_true]
    _ = #{x ∈ s | x ∈ t} / #s := by
        simp only [div_eq_mul_inv, Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
@[simp]
theorem toMeasure_legacyUniformOfFinset_apply [MeasurableSpace α] (ht : MeasurableSet t) :
    (legacyUniformOfFinset s hs).toMeasure t = #{x ∈ s | x ∈ t} / #s :=
  (toMeasure_apply_eq_toOuterMeasure_apply _ ht).trans (toOuterMeasure_legacyUniformOfFinset_apply hs t)

end Measure

end UniformOfFinset

section UniformOfFintype

/-- The uniform pmf taking the same uniform value on all of the fintype `α` -/
def legacyUniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  legacyUniformOfFinset Finset.univ Finset.univ_nonempty

variable [Fintype α] [Nonempty α]

@[simp]
theorem legacyUniformOfFintype_apply (a : α) : legacyUniformOfFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [legacyUniformOfFintype, Finset.mem_univ, legacyUniformOfFinset_apply]

@[simp]
theorem support_legacyUniformOfFintype (α : Type*) [Fintype α] [Nonempty α] :
    (legacyUniformOfFintype α).support = ⊤ :=
  Set.ext fun x => by simp [mem_support_iff]

theorem mem_support_legacyUniformOfFintype (a : α) : a ∈ (legacyUniformOfFintype α).support := by simp

section Measure

variable (s : Set α)

theorem toOuterMeasure_legacyUniformOfFintype_apply [Fintype s] :
    (legacyUniformOfFintype α).toOuterMeasure s = Fintype.card s / Fintype.card α := by
  classical
  rw [legacyUniformOfFintype, toOuterMeasure_legacyUniformOfFinset_apply, Fintype.card_subtype,
    Finset.card_univ]

theorem toMeasure_legacyUniformOfFintype_apply [MeasurableSpace α] (hs : MeasurableSet s) [Fintype s] :
    (legacyUniformOfFintype α).toMeasure s = Fintype.card s / Fintype.card α := by
  classical
  simp [legacyUniformOfFintype, Fintype.card_subtype, hs]

end Measure

end UniformOfFintype

end
end PMF
