module

public import UnityRelations.VariableDefs
public import UnityRelations.PrimeProductsDefs

/-! The uniform upper bound over any prescribed set of order primes. -/

@[expose] public section
noncomputable section

namespace Unity.VariableResults

def Upper : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Set ℕ) (k : ℕ),
    ((Variable.Rational P k).ncard : ℝ) ≤ (k.factorial : ℝ) *
      (C * PrimeProducts.rho P (Real.log (2 * (k : ℝ)))) ^ k

end Unity.VariableResults
end
