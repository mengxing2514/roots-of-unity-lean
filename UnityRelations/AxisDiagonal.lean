module

public import UnityRelations.MatrixDiscriminant

@[expose] public section

/-! Over a field where the axis size is invertible, use one constant
column and the shortened difference columns. The distinguished
(modular-characteristic) axis is intentionally excluded here. -/

namespace Unity.AxisDiagonal

open Finset Matrix
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] (n : ℕ)

def basis : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => if j = 0 then 1 else (if i = j then 1 else 0) - (if i = 0 then 1 else 0)

def invBasis : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => if i = 0 then ((n + 1 : ℕ) : K)⁻¹ else (if i = j then 1 else 0) - ((n + 1 : ℕ) : K)⁻¹

theorem sum_basis (j : Fin (n + 1)) :
    (∑ i, (basis n : Matrix _ _ K) i j) = if j = 0 then ((n + 1 : ℕ) : K) else 0 := by
  by_cases hj : j = 0
  · simp [basis,hj]
  · simp [basis,hj,sum_sub_distrib]

theorem inverse_mul_basis (h : ((n + 1 : ℕ) : K) ≠ 0) :
    (invBasis n : Matrix _ _ K) * basis n = 1 := by
  have h' : (n : K) + 1 ≠ 0 := by simpa only [Nat.cast_add, Nat.cast_one] using h
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i = 0
  · simp only [invBasis, hi, ite_true, ← mul_sum, sum_basis]
    by_cases hj : j = 0
    · simp [hj,h']
    · simp [hj,Ne.symm hj]
  · simp only [invBasis, hi, ite_false, sub_mul, sum_sub_distrib, ← mul_sum, sum_basis]
    simp_rw [ite_mul, zero_mul, one_mul, sum_ite_eq]
    by_cases hj : j = 0 <;> simp [basis,hi,hj,h']

def allOnes : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun _ _ => 1

def scaledProjector (signal : Bool) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  if signal then ((n + 1 : ℕ) : K) • 1 - allOnes n else allOnes n

def axisDiagonalEntry (signal : Bool) (j : Fin (n + 1)) : K :=
  if signal = decide (j ≠ 0) then ((n + 1 : ℕ) : K) else 0

theorem allOnes_mul_basis :
    (allOnes n : Matrix _ _ K) * basis n =
      basis n * diagonal (axisDiagonalEntry n false) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [allOnes,one_mul,sum_basis,axisDiagonalEntry]
  by_cases hj : j = 0 <;> simp [hj,basis]

theorem projector_mul_basis (s : Bool) :
    (scaledProjector n s : Matrix _ _ K) * basis n =
      basis n * diagonal (axisDiagonalEntry n s) := by
  cases s
  · simpa [scaledProjector] using (allOnes_mul_basis (K := K) n)
  · simp only [scaledProjector,ite_true,sub_mul,smul_mul_assoc,one_mul,allOnes_mul_basis]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal]
    by_cases hj : j = 0 <;> simp [axisDiagonalEntry,hj,basis,smul_eq_mul,mul_comm]

end
end Unity.AxisDiagonal
