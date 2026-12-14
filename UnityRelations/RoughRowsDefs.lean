module

public import UnityRelations.RoughConnectedDefs
public import UnityRelations.RowSpaceDefs
public import UnityRelations.VariableDefs
public import Mathlib.Data.Multiset.Filter

@[expose] public section

/-!
# Affine words and the data fixed before counting rows

Coefficients belong to occurrences. The multiset being counted
retains the roots and their multiplicities, without the coefficients.
-/
noncomputable section
namespace Unity.RoughRows
open Unity.RoughConnected Unity.RowSpace
open scoped Classical

def Valid (n d : ℕ) (M : Multiset ℂ) : Prop :=
  (∀ z ∈ M, z^(n*d) = 1) ∧ ∃ L : Multiset (ℂ × ℚ),
    L.map Prod.fst = M ∧ total L = 1 ∧ NoZero L

def outside (n d : ℕ) (B : Finset ℂ) (M : Multiset ℂ) : Multiset ℂ :=
  M.filter fun z => proj n d z ∉ B

def multiplicity (n d : ℕ) (B : Finset ℂ) (M : Multiset ℂ) (b : B) : ℕ :=
  (M.filter fun z => proj n d z = b.val).card

def rows (n d : ℕ) (B : Finset ℂ) (M : Multiset ℂ) (b : B) : Multiset ℂ :=
  (M.filter fun z => proj n d z = b.val).map (proj d n)

end Unity.RoughRows
end
