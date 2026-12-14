module

public import UnityRelations.MiddleScanAdvance
public import UnityRelations.MiddleScanRetire

/-! Scan one middle axis for a fixed high component. -/

@[expose] public section

noncomputable section
namespace Unity.MiddleScan
open Finset
open scoped Classical

/-- The shorter reference construction for a middle axis. -/
theorem exists_scan {p : ℕ} [NeZero p] (_hp : 2 ≤ p) (u : Fin p → ℂ) (X : Fin p → Row)
    (hu : ∑ i, u i = 0) (hx : NoZero (restore u X)) : Nonempty (Scan u X) := by
  obtain ⟨S⟩ := finish X
  exact ⟨⟨S.A,S.B,S.T,S.e,S.A_zero,S.B_zero,S.earlier,S.partition,S.child_ok,
    fun j => S.difference j j.isLt,S.weighted,S.late,S.positive u hu hx,S.retired u hu,
    S.retired_ok u hx⟩⟩

/-- Every occurrence either reaches a child with one of the two signs
or is retired in its own row. -/
theorem Scan.lengths {p : ℕ} [NeZero p] {u : Fin p → ℂ} {X : Fin p → Row} (S : Scan u X) :
    (∑ j, (child (S.A j) (S.B j)).card) + retiredSize S.T = ∑ i, (X i).card := by
  have he (i : Fin p) := congrArg Multiset.card (S.split i)
  simp only [Multiset.card_add,Multiset.card_sum] at he
  simp only [he,retiredSize,child,Multiset.card_add,Multiset.card_map,sum_add_distrib]
  rw [sum_fiberwise]
  ac_rfl

end Unity.MiddleScan
end
