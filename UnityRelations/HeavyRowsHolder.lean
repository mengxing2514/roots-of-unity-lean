module

public import UnityRelations.HeavyRowsBasic
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

noncomputable section
namespace Unity.HeavyRows

open Finset Filter
open scoped Classical

variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {d p q l : ℕ}

/-- Equal-exponent Hölder for an arbitrary finite number of columns.
The separate zero case allows a column norm to vanish. -/
theorem holder_columns {ι : Type*} (hq : 0 < q) (s : Finset ι)
    (w : Fin q → ι → ℝ) (A : Fin q → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hw : ∀ j x, 0 ≤ w j x) (hb : ∀ j, ∑ x ∈ s, w j x ^ q ≤ A j ^ q) :
    ∑ x ∈ s, ∏ j, w j x ≤ ∏ j, A j := by
  by_cases hpos : ∀ j, 0 < A j
  · have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    let v (j : Fin q) (x : ι) := w j x / A j
    have hv (j : Fin q) (x : ι) : 0 ≤ v j x := div_nonneg (hw j x) (hA j)
    have hvb (j : Fin q) : ∑ x ∈ s, v j x ^ q ≤ 1 := by
      simp only [v, div_pow, ← sum_div]
      exact (div_le_one (pow_pos (hpos j) q)).mpr (hb j)
    have hweight : ∑ _ : Fin q, (q : ℝ)⁻¹ = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hq'.ne']
    have hvx (x : ι) : ∏ j, v j x ≤ ∑ j, (q : ℝ)⁻¹ * v j x ^ q := by
      have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (q : ℝ)⁻¹)
        (fun j => v j x ^ q) (fun _ _ => inv_nonneg.mpr hq'.le) hweight
        (fun j _ => pow_nonneg (hv j x) _)
      refine le_trans (le_of_eq (prod_congr rfl ?_)) h
      intro j _
      exact (Real.pow_rpow_inv_natCast (hv j x) hq.ne').symm
    have hnorm : ∑ x ∈ s, ∏ j, v j x ≤ 1 := by
      refine (sum_le_sum (fun x _ => hvx x)).trans ?_
      rw [sum_comm]
      refine le_trans (sum_le_sum ?_) hweight.le
      intro j _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hq'.le) (hvb j)
    simp only [v, prod_div_distrib, ← sum_div] at hnorm
    exact (div_le_one (prod_pos fun j _ => hpos j)).mp hnorm
  · obtain ⟨j, hj⟩ := not_forall.mp hpos
    have h0 := le_antisymm (le_of_not_gt hj) (hA j)
    have hw0 (x) (hx : x ∈ s) : w j x = 0 := by
      have h := (single_le_sum (f := fun x => w j x ^ q)
        (fun z _ => pow_nonneg (hw j z) _) hx).trans (hb j)
      rw [h0, zero_pow hq.ne'] at h
      by_contra hne
      exact (pow_pos (lt_of_le_of_ne (hw j x) (Ne.symm hne)) q).not_ge h
    rw [sum_eq_zero (fun x hx => prod_eq_zero (mem_univ j) (hw0 x hx))]
    exact prod_nonneg fun j _ => hA j

/-- On a set avoiding one argument, just that column uses the moment
away from zero. All the remaining columns use the entire moment. -/
theorem holder_off (hf : Normal f) (hq : 0 < q) (z : Fin q → G) (s : Finset G)
    (j : Fin q) (hj : ∀ x ∈ s, x ≠ z j) :
    ∑ x ∈ s, ∏ i, f (x - z i) ≤
      moment f q ^ (1 / (q : ℝ)) * (1 + moment f q) ^ (((q : ℝ) - 1) / q) := by
  let a := moment f q
  have ha : 0 ≤ a := moment_nonneg hf q
  have hb : 0 ≤ 1 + a := by positivity
  let A (i : Fin q) := (if i = j then a else 1 + a) ^ (q : ℝ)⁻¹
  have hA (i) : 0 ≤ A i :=
    Real.rpow_nonneg (by split <;> assumption) _
  have hnorm (i) : ∑ x ∈ s, f (x - z i) ^ q ≤ A i ^ q := by
    unfold A
    by_cases hi : i = j
    · subst i
      rw [ite_eq_left rfl, Real.rpow_inv_natCast_pow ha hq.ne']
      exact hf.sum_off hq s (Equiv.subRight (z j)) (Equiv.subRight _).injective
        (fun x hx => sub_ne_zero.mpr (hj x hx))
    · rw [ite_eq_right hi, Real.rpow_inv_natCast_pow hb hq.ne']
      exact hf.sum_all hq s (Equiv.subRight (z i)) (Equiv.subRight _).injective
  refine (holder_columns hq s (fun i x => f (x - z i)) A hA
    (fun _ _ => hf.nonneg _) hnorm).trans_eq ?_
  rw [← mul_prod_erase _ _ (mem_univ j)]
  have heq : ∏ i ∈ univ.erase j, A i =
      ∏ _i ∈ univ.erase j, (1 + a) ^ (q : ℝ)⁻¹ := by
    exact prod_congr rfl fun i hi => by simp only [A, ite_eq_right (mem_erase.mp hi).1]
  rw [heq, prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
    ← Real.rpow_mul_natCast hb, Nat.cast_sub hq, Nat.cast_one]
  simp only [A, a, ite_true, one_mul, div_eq_mul_inv, mul_comm ((q : ℝ)⁻¹)]

/-- The numerator of the normalised weight is bounded at every nonzero class. -/
theorem holder (hf : Normal f) (y : Fin d → G) (hy : y ≠ 0) :
    R f y ≤ 2 * moment f (d + 1) ^ (1 / ((d + 1 : ℕ) : ℝ)) *
      (1 + moment f (d + 1)) ^ (((d + 1 : ℕ) - 1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  refine Real.tsum_le_of_sum_le (fun x => prod_nonneg fun _ _ => hf.nonneg _) ?_
  intro s
  rw [← sum_filter_add_sum_filter_not s (fun x => x = 0)]
  have h1 := holder_off hf (Nat.succ_pos d) (labels y) (s.filter (fun x => x = 0)) j.succ
    (fun x hx => by rw [(mem_filter.mp hx).2, labels_succ]; exact hj.symm)
  have h0 := holder_off hf (Nat.succ_pos d) (labels y) (s.filter (fun x => ¬ x = 0)) 0
    (fun x hx => by rw [labels_zero]; exact (mem_filter.mp hx).2)
  refine (add_le_add h1 h0).trans_eq ?_
  rw [← two_mul, mul_assoc]

end Unity.HeavyRows
end
