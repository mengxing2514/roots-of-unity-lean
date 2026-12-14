module

public import UnityRelations.LeafTuples
public import UnityRelations.LeafBookBatch
public import UnityRelations.LeafBookForm
public import UnityRelations.LeafPotentialJoint
public import UnityRelations.LeafShift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The increase in the point cost and the constant for one selection. -/

@[expose] public section
noncomputable section
namespace Unity.LeafSelect
open Unity.LeafBook Unity.LeafPotential Unity.LeafShift Real

variable {α : Type} {H : ℕ}

/-- Extra cost of the observed value of the old linear form. -/
def e (U : Batch α H) (b : U.book.I → ℂ) (P : ℕ) (x : α) : ℝ :=
  E (joint U.book.a b) P (U.book.x, form U.book b x) - E U.book.a P U.book.x

def K' (B C : ℝ) : ℝ := 1 + log (64 * exp 2) + 4 * LeafTuples.K B C

theorem log_record_nonneg : 0 ≤ log (64 * exp 2) :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by norm_num)))

theorem one_le_K' {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) : 1 ≤ K' B C := by
  unfold K'
  linarith only [log_record_nonneg, LeafTuples.K_nonneg hB hC]

end Unity.LeafSelect
end
