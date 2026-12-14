module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Rescaling the rows of a complex matrix

Right multiplication by an invertible matrix and multiplication of each
row by a nonzero scalar preserve all nonvanishing maximal minors. A
single such minor suffices to orthonormalize the columns.
-/

@[expose] public section

namespace Unity.IsotropicRows

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section

variable {J ι : Type*}

/-- Multiply the rows by a family of scalars. -/
def rows (c : J → ℂ) (X : Matrix J ι ℂ) : Matrix J ι ℂ :=
  Matrix.of fun j i => c j * X j i

theorem rows_apply (c : J → ℂ) (X : Matrix J ι ℂ) (j : J) (i : ι) :
    rows c X j i = c j * X j i := rfl

theorem rows_mul [Fintype ι] (c : J → ℂ) (X : Matrix J ι ℂ) (U : Matrix ι ι ℂ) :
    rows c X * U = rows c (X * U) := by
  ext j i
  simp only [Matrix.mul_apply, rows_apply, Finset.mul_sum, mul_assoc]

theorem rows_rows (c d : J → ℂ) (X : Matrix J ι ℂ) :
    rows c (rows d X) = rows (fun j => c j * d j) X := by
  ext j i
  simp only [rows_apply, mul_assoc]

variable [Fintype ι] [DecidableEq ι]

theorem det_rows (c : J → ℂ) (X : Matrix J ι ℂ) (e : ι ↪ J) :
    ((rows c X).submatrix e id).det = (∏ i, c (e i)) * (X.submatrix e id).det :=
  Matrix.det_mul_column (fun i => c (e i)) (X.submatrix e id)

theorem det_right (X : Matrix J ι ℂ) (U : Matrix ι ι ℂ) (e : ι ↪ J) :
    ((X * U).submatrix e id).det = (X.submatrix e id).det * U.det := by
  rw [Matrix.submatrix_mul X U e id id Function.bijective_id, submatrix_id_id, det_mul]

/-- Only rescalings with invertible transformations are allowed. -/
def Reach (X Y : Matrix J ι ℂ) : Prop :=
  ∃ c : J → ℂ, ∃ U : Matrix ι ι ℂ, (∀ j, c j ≠ 0) ∧ U.det ≠ 0 ∧ Y = rows c (X * U)

variable {X Y : Matrix J ι ℂ}

theorem Reach.minor (h : Reach X Y) (e : ι ↪ J) (he : (X.submatrix e id).det ≠ 0) :
    (Y.submatrix e id).det ≠ 0 := by
  obtain ⟨c, U, hc, hU, rfl⟩ := h
  rw [det_rows, det_right]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hc (e i)) (mul_ne_zero he hU)

theorem Reach.extend (h : Reach X Y) {d : J → ℂ} {W : Matrix ι ι ℂ}
    (hd : ∀ j, d j ≠ 0) (hW : W.det ≠ 0) : Reach X (rows d Y * W) := by
  obtain ⟨c, U, hc, hU, rfl⟩ := h
  refine ⟨fun j => d j * c j, U * W, fun j => mul_ne_zero (hd j) (hc j), ?_, ?_⟩
  · rw [det_mul]
    exact mul_ne_zero hU hW
  · rw [rows_rows, rows_mul, Matrix.mul_assoc]

variable [Fintype J]

theorem gram_pos (e : ι ↪ J) (he : (X.submatrix e id).det ≠ 0) :
    (Xᴴ * X).PosDef := by
  apply Matrix.PosDef.conjTranspose_mul_self
  intro v w h
  apply Matrix.mulVec_injective_of_det_ne_zero he
  exact congrArg (fun z => z ∘ e) h

/-- Factor the positive definite Gram matrix and invert its square root. -/
theorem whiten (e : ι ↪ J) (he : (X.submatrix e id).det ≠ 0) :
    ∃ W : Matrix ι ι ℂ, W.det ≠ 0 ∧ (X * W)ᴴ * (X * W) = 1 := by
  have h := gram_pos e he
  let R := CFC.sqrt (Xᴴ * X)
  have hr : Rᴴ * R = Xᴴ * X := by
    have hR : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    rw [hR.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg
  have hdet : R.det ≠ 0 := by
    intro hz
    have hne := h.posSemidef.posDef_iff_det_ne_zero.mp h
    rw [← hr, det_mul, hz, mul_zero] at hne
    exact hne rfl
  have hi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨R⁻¹, ?_, ?_⟩
  · have hd := congrArg Matrix.det hi
    rw [det_mul, det_one] at hd
    exact right_ne_zero_of_mul_eq_one hd
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, ← hr,
      Matrix.mul_assoc Rᴴ R, hi, Matrix.mul_one, ← conjTranspose_mul, hi, conjTranspose_one]

end

end Unity.IsotropicRows
