module

public import UnityRelations.ProgressionVarianceDefs
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! Rows sampled along two directions in a cyclic group. -/
noncomputable section
namespace Unity.SampledRank
open Unity.ProgressionVariance

abbrev Index (T : ℕ) := Fin (10*T) × Fin (10*T)

variable {m : ℕ} {ι : Type*}

/-- The three column blocks carry coefficients one, j and k. -/
def sample (v : ZMod m → ι → ℂ) (T : ℕ) (A B C : ZMod m) :
    Matrix (Index T) (Fin 3 × ι) ℂ :=
  Matrix.of fun jk ui =>
    let n := point A B C jk.1.val jk.2.val
    if ui.1 = 0 then v n ui.2
    else if ui.1 = 1 then (jk.1.val : ℂ) * v n ui.2
    else (jk.2.val : ℂ) * v n ui.2

variable [Fintype ι] [NeZero m] [DecidableEq ι]

def Isotropic (v : ZMod m → ι → ℂ) : Prop :=
  ∀ s t : ι, (∑ n, star (v n s) * v n t) = if s = t then 1 else 0

def RowBound (v : ZMod m → ι → ℂ) (ρ : ℝ) : Prop :=
  ∀ n, (∑ i, ‖v n i‖^2) ≤ 4 * ρ * (Fintype.card ι : ℝ) / m

/-- The sum of missing dimensions over the generating pairs. -/
def deficit (v : ZMod m → ι → ℂ) (T : ℕ) : ℝ :=
  ∑ B, ∑ C, ∑ A, if Good B C then
    ((3 * Fintype.card ι - (sample v T A B C).rank : ℕ) : ℝ) else 0

end Unity.SampledRank
end
