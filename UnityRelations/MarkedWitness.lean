module

public import UnityRelations.MarkedChain
public import UnityRelations.SmallRows

@[expose] public section

/-! A finite family with exactly the polynomial used in the rational calculation. -/
noncomputable section
namespace Unity.Marked

open Unity.Marked.Small

/-- The actual family obtained after the prime 23. -/
def witness : Family 223092870 := through23 Small.E Small.hinj Small.hne

theorem poly_witness : poly witness = Small.finalPoly :=
  poly_through23 Small.E Small.hinj Small.hne H₁ H₂ B₁ B₂ weight_E weight_blocked_E

theorem witness_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Small.finalPoly.eval x ≤ Small.finalPoly.eval y := by
  rw [← poly_witness]
  simp only [poly, weight, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_le_sum fun s _ => pow_le_pow_left₀ hx hxy s.card

end Unity.Marked
end
