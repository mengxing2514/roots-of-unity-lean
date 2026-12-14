module

public import UnityRelations.DividedRowsDefs
import Mathlib.Tactic.Ring

/-!
# Divided differences for the two coordinates of each point

The recursion gives a polynomial even when the two arguments coincide.
Multiplying by the base coordinate gives the logarithmic derivative at
the base. No division by a coordinate is needed.
-/

@[expose] public section

noncomputable section
namespace Unity.DividedRows
open MvPolynomial

variable {α : Type*} {r u : ℕ}

/-- The divided difference of the powers of a single variable. -/
def diffPow (i : Var u) (a : ℂ) : ℕ → MvPolynomial (Var u) ℂ
  | 0 => 0
  | n + 1 => X i ^ n + C a * diffPow i a n

theorem diffPow_degree (i : Var u) (a : ℂ) (n : ℕ) :
    (diffPow i a n).totalDegree ≤ n := by
  induction n with
  | zero => simp [diffPow]
  | succ n ih =>
    rw [diffPow]
    apply (totalDegree_add _ _).trans
    apply max_le
    · rw [totalDegree_X_pow]
      exact Nat.le_succ _
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact ih.trans (Nat.le_succ _)

theorem diffPow_sub (i : Var u) (a : ℂ) (n : ℕ) (t : Var u → ℂ) :
    eval t (diffPow i a n) * (t i - a) = t i ^ n - a ^ n := by
  induction n with
  | zero => simp [diffPow]
  | succ n ih =>
    rw [diffPow, map_add, map_mul, eval_C, map_pow, eval_X, add_mul,
      mul_assoc a, ih, pow_succ, pow_succ]
    ring

theorem diffPow_at (i : Var u) (n : ℕ) (t : Var u → ℂ) :
    eval t (diffPow i (t i) n) * t i = (n : ℂ) * t i ^ n := by
  induction n with
  | zero => simp [diffPow]
  | succ n ih =>
    rw [diffPow, map_add, map_mul, eval_C, map_pow, eval_X, add_mul,
      mul_assoc (t i), ih, pow_succ, Nat.cast_succ]
    ring

/-- Change the second coordinate first, followed by the first one. -/
def divided (Y Z : α → Fin u → ℂ) (x : α)
    (j k : A r u → ℕ) (B : Matrix (A r u) (Fin r) ℂ) :
    Matrix (A r u) (A r u) (MvPolynomial (Var u) ℂ) :=
  Matrix.of fun a => Sum.elim (fun l => C (B a l)) fun i =>
    if i.1 = 0 then diffPow (0, i.2) (Y x i.2) (j a) * X (1, i.2) ^ k a
    else C (Y x i.2 ^ j a) * diffPow (1, i.2) (Z x i.2) (k a)

theorem divided_degree (Y Z : α → Fin u → ℂ) (x : α)
    (j k : A r u → ℕ) (B : Matrix (A r u) (Fin r) ℂ) (a b : A r u) :
    (divided Y Z x j k B a b).totalDegree ≤ j a + k a := by
  cases b with
  | inl l => simp [divided]
  | inr i =>
    simp only [divided, Matrix.of_apply, Sum.elim_inr]
    split
    · apply (totalDegree_mul _ _).trans
      exact Nat.add_le_add (diffPow_degree ..) (totalDegree_X_pow ..).le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C]
      exact Nat.add_le_add (Nat.zero_le _) (diffPow_degree ..)

theorem det_degree {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Var u) ℂ)) (w : ι → ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ w i) :
    M.det.totalDegree ≤ ∑ i, w i := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [← map_intCast (C : ℂ →+* MvPolynomial (Var u) ℂ), totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum fun i _ => h (σ i) i).trans_eq (Equiv.sum_comp σ w)

end Unity.DividedRows
end
