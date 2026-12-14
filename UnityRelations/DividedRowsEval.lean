module

public import UnityRelations.DividedRowsPolynomial
import Mathlib.Tactic.Ring

/-!
# Evaluation identities for the divided difference matrix
-/

@[expose] public section

noncomputable section
namespace Unity.DividedRows
open MvPolynomial

variable {α : Type*} {r u : ℕ} (Y Z : α → Fin u → ℂ) (x : α)
    (j k : A r u → ℕ) (B : Matrix (A r u) (Fin r) ℂ)

theorem divided_at :
    (eval (point Y Z x)).mapMatrix (divided Y Z x j k B) *
      Matrix.diagonal (Sum.elim (fun _ : Fin r => (1 : ℂ)) (point Y Z x)) =
    derivativeMatrix Y Z x j k B := by
  ext a b
  rw [Matrix.mul_diagonal]
  cases b with
  | inl l => simp [divided, derivativeMatrix]
  | inr i =>
    have hy := diffPow_at (0, i.2) (j a) (point Y Z x)
    have hz := diffPow_at (1, i.2) (k a) (point Y Z x)
    simp only [point, one_ne_zero, ↓reduceIte] at hy hz
    by_cases hi : i.1 = 0
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, divided,
        derivativeMatrix, Matrix.of_apply, Sum.elim_inr, hi, ↓reduceIte,
        map_mul, map_pow, eval_X, point, one_ne_zero]
      rw [mul_right_comm, hy]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, divided,
        derivativeMatrix, Matrix.of_apply, Sum.elim_inr, hi, ↓reduceIte,
        map_mul, eval_C, point]
      rw [mul_assoc, hz]
      ring

theorem eval_divided_ne (h : (derivativeMatrix Y Z x j k B).det ≠ 0) :
    eval (point Y Z x) (divided Y Z x j k B).det ≠ 0 := by
  rw [← divided_at, Matrix.det_mul, ← RingHom.map_det] at h
  exact left_ne_zero_of_mul h

/-- The two changed columns recover the difference of the monomials. -/
theorem divided_sub (y : α) (a : A r u) (i : Fin u) (c : ℂ) :
    eval (point Y Z y) (divided Y Z x j k B a (.inr (0, i))) *
        (c * (Y y i - Y x i)) +
    eval (point Y Z y) (divided Y Z x j k B a (.inr (1, i))) *
        (c * (Z y i - Z x i)) =
      c * Y y i ^ j a * Z y i ^ k a - c * Y x i ^ j a * Z x i ^ k a := by
  have hy := diffPow_sub (0, i) (Y x i) (j a) (point Y Z y)
  have hz := diffPow_sub (1, i) (Z x i) (k a) (point Y Z y)
  simp only [point, one_ne_zero, ↓reduceIte] at hy hz
  simp only [divided, Matrix.of_apply, Sum.elim_inr, one_ne_zero, ↓reduceIte,
    map_mul, map_pow, eval_X, eval_C, point]
  rw [mul_comm c (Y y i - Y x i), mul_mul_mul_comm, hy, mul_mul_mul_comm (Y x i ^ j a), hz]
  ring

end Unity.DividedRows
end
