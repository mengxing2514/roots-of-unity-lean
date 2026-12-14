import UniformCount.FiniteEntropyDefs

/-! Uniform finite means and the partition into fibers of an observation. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {Ω Γ α β ι : Type}

private theorem sum_div_scalar (s : Finset Ω) (f : Ω → ℝ) (c : ℝ) :
    (∑ w ∈ s, f w) / c = ∑ w ∈ s, f w / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem mean_congr {s : Finset Ω} {f g : Ω → ℝ} (h : ∀ w ∈ s, f w = g w) :
    mean s f = mean s g := by
  rw [mean, mean, Finset.sum_congr rfl h]

theorem mean_mono {s : Finset Ω} {f g : Ω → ℝ} (h : ∀ w ∈ s, f w ≤ g w) :
    mean s f ≤ mean s g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_nonneg {s : Finset Ω} {f : Ω → ℝ} (h : ∀ w ∈ s, 0 ≤ f w) :
    0 ≤ mean s f :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

@[simp] theorem mean_empty (f : Ω → ℝ) : mean ∅ f = 0 := by
  simp [mean]

@[simp] theorem mean_zero (s : Finset Ω) : mean s (fun _ => 0) = 0 := by
  simp [mean]

theorem mean_const {s : Finset Ω} (hs : s.Nonempty) (c : ℝ) :
    mean s (fun _ => c) = c := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  rw [mean, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hc.ne']

theorem mean_add (s : Finset Ω) (f g : Ω → ℝ) :
    mean s (fun w => f w + g w) = mean s f + mean s g := by
  rw [mean, Finset.sum_add_distrib, add_div, mean, mean]

theorem mean_sub (s : Finset Ω) (f g : Ω → ℝ) :
    mean s (fun w => f w - g w) = mean s f - mean s g := by
  rw [mean, Finset.sum_sub_distrib, sub_div, mean, mean]

theorem mean_neg (s : Finset Ω) (f : Ω → ℝ) :
    mean s (fun w => -f w) = -mean s f := by
  rw [mean, Finset.sum_neg_distrib, neg_div, mean]

theorem mean_const_mul (s : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    mean s (fun w => c * f w) = c * mean s f := by
  rw [mean, ← Finset.mul_sum, mul_div_assoc, mean]

theorem mean_mul_const (s : Finset Ω) (f : Ω → ℝ) (c : ℝ) :
    mean s (fun w => f w * c) = mean s f * c := by
  rw [mean, ← Finset.sum_mul, ← div_mul_eq_mul_div, mean]

theorem mean_div_const (s : Finset Ω) (f : Ω → ℝ) (c : ℝ) :
    mean s (fun w => f w / c) = mean s f / c := by
  rw [mean, ← sum_div_scalar, div_right_comm, mean]

theorem mean_sum (s : Finset Ω) (t : Finset ι) (f : Ω → ι → ℝ) :
    mean s (fun w => ∑ i ∈ t, f w i) = ∑ i ∈ t, mean s (fun w => f w i) := by
  unfold mean
  rw [Finset.sum_comm, sum_div_scalar]

theorem mean_comm (s : Finset Ω) (t : Finset Γ) (f : Ω → Γ → ℝ) :
    mean s (fun w => mean t (fun v => f w v)) =
      mean t (fun v => mean s (fun w => f w v)) := by
  unfold mean
  rw [← sum_div_scalar, ← sum_div_scalar, Finset.sum_comm, div_right_comm]

theorem mean_product (s : Finset Ω) (t : Finset Γ) (f : Ω × Γ → ℝ) :
    mean (s ×ˢ t) f = mean s (fun w => mean t (fun v => f (w, v))) := by
  unfold mean
  rw [Finset.sum_product, Finset.card_product, Nat.cast_mul, ← sum_div_scalar, div_div,
    mul_comm (s.card : ℝ)]

@[simp] theorem mem_cell {s : Finset Ω} {x : Ω → α} {v w : Ω} :
    v ∈ cell s x w ↔ v ∈ s ∧ x v = x w :=
  Finset.mem_filter

theorem cell_mem {s : Finset Ω} {w : Ω} (x : Ω → α) (hw : w ∈ s) :
    w ∈ cell s x w :=
  mem_cell.mpr ⟨hw, rfl⟩

theorem cell_nonempty {s : Finset Ω} {w : Ω} (x : Ω → α) (hw : w ∈ s) :
    (cell s x w).Nonempty :=
  ⟨w, cell_mem x hw⟩

theorem cell_subset (s : Finset Ω) (x : Ω → α) (w : Ω) :
    cell s x w ⊆ s :=
  Finset.filter_subset _ _

theorem cell_eq_of_eq (s : Finset Ω) {x : Ω → α} {v w : Ω} (he : x v = x w) :
    cell s x v = cell s x w := by
  ext u
  simp only [mem_cell, he]

theorem cell_eq_of_mem {s : Finset Ω} {x : Ω → α} {v w : Ω} (hv : v ∈ cell s x w) :
    cell s x v = cell s x w :=
  cell_eq_of_eq s (mem_cell.mp hv).2

theorem cell_cell (s : Finset Ω) (x : Ω → α) (z : Ω → β) (w : Ω) :
    cell (cell s z w) x w = cell s (fun v => (x v, z v)) w := by
  ext v
  simp only [mem_cell, Prod.mk.injEq, and_assoc, and_comm]

theorem cell_pair (s : Finset Ω) (x : Ω → α) (z : Ω → β) (w : Ω) :
    cell s (fun v => (x v, z v)) w = cell s x w ∩ cell s z w := by
  ext v
  simp [and_assoc, and_left_comm, and_comm]

theorem cell_product (s : Finset Ω) (t : Finset Γ) (x : Ω → α) (z : Γ → β)
    (w : Ω × Γ) :
    cell (s ×ˢ t) (fun v => (x v.1, z v.2)) w = cell s x w.1 ×ˢ cell t z w.2 := by
  ext v
  simp only [mem_cell, Finset.mem_product, Prod.mk.injEq, and_assoc, and_left_comm, and_comm]

/-- Every point contributes once for each member of its own cell, with the
reciprocal cell size as weight. This holds even when the whole sample is empty. -/
theorem mean_cell (s : Finset Ω) (x : Ω → α) (f : Ω → ℝ) :
    mean s (fun w => mean (cell s x w) f) = mean s f := by
  have hexpand (w : Ω) : mean (cell s x w) f =
      ∑ v ∈ s, if x v = x w then f v / ((cell s x v).card : ℝ) else 0 := by
    rw [mean, sum_div_scalar]
    calc
      _ = ∑ v ∈ cell s x w, f v / ((cell s x v).card : ℝ) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [cell_eq_of_mem hv]
      _ = _ := Finset.sum_filter (fun v => x v = x w)
        (fun v => f v / ((cell s x v).card : ℝ))
  rw [mean, mean]
  congr 1
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hc : (0 : ℝ) < (cell s x v).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (cell_nonempty x hv))
  calc
    _ = ∑ _ ∈ cell s x v, f v / ((cell s x v).card : ℝ) := by
      unfold cell
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases he : x v = x w
      · rw [ite_eq_left he, ite_eq_left he.symm]
      · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
    _ = f v := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hc.ne']

end
end UniformCount
