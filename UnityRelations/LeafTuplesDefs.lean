module

public import UnityRelations.LeafHeavy
public import UnityRelations.LeafEnergyPairs
public import UnityRelations.RowSpaceMulti

/-!
# A finite family of row tuples

Each index carries one choice of signed coefficients. The object counted
is the family of multisets of roots after forgetting those coefficients.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafTuples
open Unity.MiddleScan Finset Real

variable {α : Type*} {ι : Type} (L : α → ι → Row)

def Rts (x : α) (i : ι) : Multiset ℂ := (L x i).map Prod.fst

def rowSums (x : α) : ι → ℂ := LeafHeavy.sums (L x)

def target [Fintype ι] (g : ι → ℂ) (β : ℂ) (x : α) : ℂ :=
  β - ∑ i, g i * value (L x i)

/-- The constant after the transfer to row vectors and the subspace estimate. -/
def K (B C : ℝ) : ℝ :=
  let J := LeafEnergy.C * (1 + 2 * C)
  J + (J + 2) * log B

theorem K_nonneg {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) : 0 ≤ K B C := by
  have he := LeafEnergy.C_pos
  have hl := Real.log_nonneg hB
  unfold K
  dsimp only
  positivity

end Unity.LeafTuples
end
