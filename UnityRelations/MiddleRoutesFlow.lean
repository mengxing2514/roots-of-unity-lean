module

public import UnityRelations.MiddleRoutesProject
public import UnityRelations.MiddleRoutesSlots

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis
open scoped Classical

variable {p m d : ℕ} [NeZero p] {u : Fin p → ℂ} {X : Fin p → Row}
  {D : Fin p → Multiset ℂ}

/-- Only B moves away from the original index. W comprises all other
positions, including retired positions and unused slots. -/
def flow (m d : ℕ) (S : Scan u X) (W : Fin p → Multiset ℂ) (i j : Fin p) : Multiset ℂ :=
  (if i = j then W i else 0) + (if S.e j = i then projected m d (S.B j) else 0)

theorem flow_total (m d : ℕ) (S : Scan u X) (W : Fin p → Multiset ℂ) (i : Fin p) :
    ∑ j, flow m d S W i j =
      W i + projected m d (∑ j ∈ univ.filter (fun j => S.e j = i), S.B j) := by
  rw [projected_sum]
  simp only [flow, sum_add_distrib, sum_filter]
  simp

theorem flow_child (m d : ℕ) (S : Scan u X) (W : Fin p → Multiset ℂ)
    (hw : ∀ i, projected m d (S.A i) ≤ W i) (j : Fin p) :
    projected m d (child (S.A j) (S.B j)) ≤ ∑ i, flow m d S W i j := by
  rw [projected_child]
  simp only [flow, sum_add_distrib, sum_ite_eq', sum_ite_eq, mem_univ, ite_true]
  exact Multiset.add_le_add_right (hw j)

theorem exists_flow (S : Scan u X) (hD : ∀ i, projected m d (X i) ≤ D i) :
    ∃ W : Fin p → Multiset ℂ, (∀ i, projected m d (S.A i) ≤ W i) ∧
      ∀ i, ∑ j, flow m d S W i j = D i := by
  choose R hR using fun i => Multiset.le_iff_exists_add.mp (hD i)
  let W (i : Fin p) := projected m d (S.T i) + projected m d (S.A i) + R i
  refine ⟨W,fun i => ?_,fun i => ?_⟩
  · exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _)
  · rw [flow_total, hR i, S.split i, projected_add, projected_add]
    unfold W
    ac_rfl

theorem realize_flow (S : Scan u X) (hD : ∀ i, projected m d (X i) ≤ D i) :
    ∃ f : ∀ i, ↥(D i) → Fin p, ∃ W : Fin p → Multiset ℂ,
      (∀ i, projected m d (S.A i) ≤ W i) ∧
      ∀ i j, alloc (D i) (f i) j = flow m d S W i j := by
  obtain ⟨W,hW,ht⟩ := exists_flow S hD
  choose f hf using fun i => allocate (D i) _ (ht i)
  exact ⟨f,W,hW,hf⟩

end Unity.MiddleRoutes
end
