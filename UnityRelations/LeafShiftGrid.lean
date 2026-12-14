module

public import UnityRelations.LeafShiftDefs
public import UnityRelations.LeafShiftTest

/-! # Nonnegativity of the quadratic test -/

@[expose] public section
noncomputable section
namespace Unity.LeafShift
open Unity.Correlation Finset
open scoped Classical

variable {ι α G J : Type*} [Fintype ι] [Fintype α] [AddCommGroup G] {t : ι → ℝ}

private theorem finite_square [Fintype J] (T : Finset ℂ) (f : J → ℂ → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ y ∈ T, f i y * f j y := by
  have hr (i : J) : (∑ j, ∑ y ∈ T, f i y * f j y) =
      ∑ y ∈ T, f i y * ∑ j, f j y := by
    rw [sum_comm]
    simp_rw [mul_sum]
  simp_rw [hr]
  rw [sum_comm]
  refine sum_nonneg fun y _ => ?_
  rw [← sum_mul]
  exact mul_self_nonneg _

theorem grid_nonneg [IsAddTorsionFree G] (a : ι → G × ℂ) (ht : ∀ i, 0 ≤ t i)
    (x : G) (u : α → ℂ) (s : ℝ)
    (hs : Summable (fun p : Config ι × Config ι =>
      weight t p.1 * weight t p.2 * kernel x u s (value a p.1) (value a p.2))) :
    0 ≤ ∑' p : Config ι × Config ι,
      weight t p.1 * weight t p.2 * kernel x u s (value a p.1) (value a p.2) := by
  rw [← (sampleEquiv ι).tsum_eq]
  refine le_of_le_of_eq ?_ ((sampleEquiv ι).summable_iff.mpr hs).tsum_sigma.symm
  apply tsum_nonneg
  intro r
  rw [tsum_fintype, Fintype.sum_prod_type]
  let R := univ.image (fun i : Row r => rowValue a i)
  obtain ⟨T, φ, hφ⟩ := finite_test x u s R
  have he (i j : Row r) :
      weight t (samples ⟨r,i,j⟩).1 * weight t (samples ⟨r,i,j⟩).2 *
        kernel x u s (value a (samples ⟨r,i,j⟩).1) (value a (samples ⟨r,i,j⟩).2) =
      gridWeight t r * ∑ y ∈ T, φ (rowValue a i) y * φ (rowValue a j) y := by
    rw [samples_weight, hφ _ _ (by rw [samples_add]; exact mem_image_of_mem _ (mem_univ i))]
    simp only [samples_add, samples_sub]
  change 0 ≤ ∑ i : Row r, ∑ j : Row r, weight t (samples ⟨r,i,j⟩).1 *
    weight t (samples ⟨r,i,j⟩).2 *
      kernel x u s (value a (samples ⟨r,i,j⟩).1) (value a (samples ⟨r,i,j⟩).2)
  simp only [he, ← mul_sum]
  have hw : 0 ≤ gridWeight t r := prod_nonneg fun i _ => pow_nonneg (ht i) _
  exact mul_nonneg hw (finite_square T (fun i : Row r => φ (rowValue a i)))

end Unity.LeafShift
end
