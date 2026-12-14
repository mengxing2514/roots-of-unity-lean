module

public import UnityRelations.IsotropicRowsPotential
public import UnityRelations.IsotropicRowsShrink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isotropic row rescaling for a regular cover by bases

On a nearly maximal sum of logarithmic minor volumes, shrinking one row
and orthonormalizing again can increase the potential only slightly.
The regular cover controls the cost of the shrinkage, which gives the
uniform row bound.
-/

@[expose] public section

namespace Unity.IsotropicRows

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]

variable [DecidableEq J] {Y : Matrix J ι ℂ} {W : Matrix ι ι ℂ}

omit [Fintype J] in
private theorem change_minor (j : J) (e : ι ↪ J) (he : (Y.submatrix e id).det ≠ 0)
    (hw : W.det ≠ 0) :
    log ‖((rows (half j) Y * W).submatrix e id).det‖ =
      log ‖(Y.submatrix e id).det‖ + log ‖W.det‖ -
      (if j ∈ univ.image e then log 2 else 0) := by
  rw [det_right, det_rows, half_prod, norm_mul, norm_mul]
  have hy := (norm_pos_iff.mpr he).ne'
  have hw' := (norm_pos_iff.mpr hw).ne'
  by_cases hj : j ∈ univ.image e
  · rw [ite_eq_left hj, ite_eq_left hj, show ‖(1 : ℂ) / 2‖ = 1 / 2 by norm_num,
      Real.log_mul (mul_ne_zero (by norm_num) hy) hw', Real.log_mul (by norm_num) hy,
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  · rw [ite_eq_right hj, ite_eq_right hj, norm_one, one_mul, Real.log_mul hy hw', sub_zero]

theorem change_potential (e : J → ι ↪ J) (he : ∀ b, (Y.submatrix (e b) id).det ≠ 0)
    (j : J) (hc : (univ.filter (fun b => j ∈ univ.image (e b))).card = Fintype.card ι)
    (hw : W.det ≠ 0) :
    potential e (rows (half j) Y * W) = potential e Y +
      Fintype.card J * log ‖W.det‖ - Fintype.card ι * log 2 := by
  have hsum : ∑ b, (if j ∈ univ.image (e b) then log 2 else 0) =
      Fintype.card ι * log 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]
  unfold potential
  simp only [fun b => change_minor j (e b) (he b) hw, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A regular family of nonzero maximal minors yields a matrix with
orthonormal columns and uniformly small squared row norms. -/
theorem balance [Nonempty J] (X : Matrix J ι ℂ) (e : J → ι ↪ J) (hr : 0 < Fintype.card ι)
    (he : ∀ b, (X.submatrix (e b) id).det ≠ 0)
    (hc : ∀ j : J, (univ.filter (fun b => j ∈ univ.image (e b))).card = Fintype.card ι) :
    ∃ c : J → ℂ, ∃ U : Matrix ι ι ℂ, (∀ j, c j ≠ 0) ∧ U.det ≠ 0 ∧
      let v := fun j i => c j * (X * U) j i
      (∀ s t, ∑ j, star (v j s) * v j t = if s = t then 1 else 0) ∧
      ∀ j, ∑ i, ‖v j i‖ ^ 2 ≤ 4 * (Fintype.card ι : ℝ) / Fintype.card J := by
  have hr' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hr
  have hN : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  obtain ⟨Y, hy, ht, hsup⟩ := near_sup e he (half_pos hr')
  have hminor (b : J) := hy.minor (e b) (he b)
  have hrow (j : J) : ∑ i, ‖Y j i‖ ^ 2 ≤ 4 * (Fintype.card ι : ℝ) / Fintype.card J := by
    have hne : ((rows (half j) Y).submatrix (e j) id).det ≠ 0 := by
      rw [det_rows]
      exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => half_ne_zero j (e j i)) (hminor j)
    obtain ⟨W, hw, hz⟩ := whiten (e j) hne
    have hle := hsup _ (hy.extend (half_ne_zero j) hw) hz
    rw [change_potential e hminor j (hc j) hw] at hle
    have hg := mul_le_mul_of_nonneg_left (gain ht j hw hz) hN.le
    have hlog : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [le_div_iff₀ hN]
    linarith only [hg, hle, mul_le_mul_of_nonneg_left hlog hr'.le]
  obtain ⟨c, U, hcn, hu, rfl⟩ := hy
  refine ⟨c, U, hcn, hu, ?_, hrow⟩
  intro s t
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, rows_apply]
    using congrArg (fun A => A s t) ht

end

end Unity.IsotropicRows
