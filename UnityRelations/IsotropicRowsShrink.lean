module

public import UnityRelations.IsotropicRowsBasic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Halving one row

After halving a row, the Gram determinant is one minus three quarters
of that row's squared norm. Restoring orthonormal columns therefore
increases the logarithm of every nonzero minor by a controlled amount.
-/

@[expose] public section

namespace Unity.IsotropicRows

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section

variable {J ι : Type*}

variable [DecidableEq J]

/-- The row multipliers for halving a single row. -/
def half (j l : J) : ℂ := if l = j then 1 / 2 else 1

theorem half_ne_zero (j l : J) : half j l ≠ 0 := by
  unfold half
  split <;> norm_num

theorem half_prod [Fintype ι] (j : J) (e : ι ↪ J) :
    ∏ i, half j (e i) = if j ∈ univ.image e then 1 / 2 else 1 := by
  rw [← Finset.prod_image (f := half j) e.injective.injOn]
  exact Finset.prod_ite_eq' _ j (fun _ => (1 : ℂ) / 2)

variable [Fintype J] [Fintype ι] [DecidableEq ι] {Y : Matrix J ι ℂ}

omit [Fintype ι] in
private theorem gram_half (hY : Yᴴ * Y = 1) (j : J) :
    (rows (half j) Y)ᴴ * rows (half j) Y =
      1 + replicateCol Unit (fun i => -(3 / 4 : ℂ) * star (Y j i)) * replicateRow Unit (Y j) := by
  ext s t
  let f (l : J) := star (Y l s) * Y l t
  let g (l : J) := if l = j then -(3 / 4 : ℂ) * star (Y j s) * Y j t else 0
  have hsum : ∑ l, f l = (1 : Matrix ι ι ℂ) s t := by
    simpa only [f, Matrix.mul_apply, conjTranspose_apply] using congrArg (fun A => A s t) hY
  have hg : ∑ l, g l = -(3 / 4 : ℂ) * star (Y j s) * Y j t := by simp [g]
  have h (l : J) : star (rows (half j) Y l s) * rows (half j) Y l t = f l + g l := by
    by_cases hl : l = j
    · subst l
      norm_num [f, g, rows_apply, half, Complex.star_def]
      ring
    · simp [f, g, rows_apply, half, hl]
  rw [Matrix.mul_apply, Matrix.add_apply]
  simp only [conjTranspose_apply, h, Finset.sum_add_distrib, hsum, hg]
  simp [Matrix.mul_apply]

theorem gram_half_det (hY : Yᴴ * Y = 1) (j : J) :
    ((rows (half j) Y)ᴴ * rows (half j) Y).det =
      ((1 - 3 / 4 * ∑ i, ‖Y j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [gram_half hY, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct]
  have h (i : ι) : Y j i * (-(3 / 4 : ℂ) * star (Y j i)) =
      -(3 / 4 : ℂ) * ((‖Y j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h, ← Finset.mul_sum]
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sum]
  norm_num
  ring

/-- The logarithmic gain from restoring column orthonormality. -/
theorem gain (hY : Yᴴ * Y = 1) (j : J) {W : Matrix ι ι ℂ} (hw : W.det ≠ 0)
    (hT : (rows (half j) Y * W)ᴴ * (rows (half j) Y * W) = 1) :
    3 / 8 * (∑ i, ‖Y j i‖ ^ 2) ≤ log ‖W.det‖ := by
  let x := 1 - 3 / 4 * ∑ i, ‖Y j i‖ ^ 2
  have hdet := congrArg Matrix.det hT
  rw [conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rows (half j) Y)ᴴ (rows (half j) Y),
    det_mul, det_conjTranspose, det_mul, gram_half_det hY, det_one] at hdet
  have hx : x * ‖W.det‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      ← Complex.star_def, Complex.ofReal_one]
    refine Eq.trans ?_ hdet
    dsimp only [x]
    ring
  have hw' : 0 < ‖W.det‖ := norm_pos_iff.mpr hw
  have hp : 0 < x := pos_of_mul_pos_left (by rw [hx]; norm_num : 0 < x * ‖W.det‖ ^ 2)
    (sq_nonneg _)
  have hlog := congrArg Real.log hx
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow, Real.log_one, Nat.cast_ofNat] at hlog
  have hle := Real.log_le_sub_one_of_pos hp
  dsimp only [x] at hlog hle
  linarith only [hlog, hle]

end

end Unity.IsotropicRows
