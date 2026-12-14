module

public import UnityRelations.RowSpace

/-!
# Several rows sharing a linear or affine constraint

The witnesses are chosen simultaneously. Row totals may vary, but their
whole vector must lie in the specified subspace or its translate.
-/

@[expose] public section

noncomputable section
namespace Unity.RowSpace
open scoped Classical
variable {I : Type*} {m : ℕ} {W : Submodule ℚ (I → ℂ)} {S : I → Multiset ℂ}

def Rows (m : ℕ) (W : Submodule ℚ (I → ℂ)) (S : I → Multiset ℂ) : Prop :=
  ∃ L : I → Multiset (ℂ × ℚ), (∀ i, (L i).map Prod.fst = S i) ∧
    (∀ i, ∀ z ∈ S i, z ^ m = 1) ∧ (∀ i, NoZero (L i)) ∧ (fun i => total (L i)) ∈ W

def RowsAt (m : ℕ) (W : Submodule ℚ (I → ℂ)) (β : I → ℂ) (S : I → Multiset ℂ) : Prop :=
  ∃ L : I → Multiset (ℂ × ℚ), (∀ i, (L i).map Prod.fst = S i) ∧
    (∀ i, ∀ z ∈ S i, z ^ m = 1) ∧ (∀ i, NoZero (L i)) ∧ (fun i => total (L i)) - β ∈ W

/-- Project the current constraint onto a single row. -/
def targets (W : Submodule ℚ (I → ℂ)) (i : I) : Submodule ℚ ℂ :=
  W.map (LinearMap.proj i)

/-- After reading row i, restrict the vector of totals using the rational
span of the roots actually observed. -/
def narrow (W : Submodule ℚ (I → ℂ)) (i : I) (T : Multiset ℂ) : Submodule ℚ (I → ℂ) :=
  W ⊓ (Submodule.span ℚ (T.toFinset : Set ℂ)).comap (LinearMap.proj i)

theorem Rows.project (h : Rows m W S) (i : I) : Row m (targets W i) (S i) := by
  obtain ⟨L,he,hm,hf,hw⟩ := h
  exact ⟨hm i,L i,he i,Submodule.mem_map.mpr ⟨_,hw,rfl⟩,hf i⟩

theorem Rows.restrict (h : Rows m W S) (i : I) : Rows m (narrow W i (S i)) S := by
  obtain ⟨L,he,hm,hf,hw⟩ := h
  refine ⟨L,he,hm,hf,hw,?_⟩
  change total (L i) ∈ Submodule.span ℚ ((S i).toFinset : Set ℂ)
  refine total_mem_span (L i) _ fun p hp => Submodule.subset_span ?_
  exact Multiset.mem_toFinset.mpr (he i ▸ Multiset.mem_map_of_mem Prod.fst hp)

theorem RowsAt.linear {β : I → ℂ} (h : RowsAt m W β S) :
    Rows m (W ⊔ Submodule.span ℚ {β}) S := by
  obtain ⟨L,he,hm,hf,hw⟩ := h
  refine ⟨L,he,hm,hf,Submodule.mem_sup.mpr ⟨_,hw,β,Submodule.subset_span ?_,sub_add_cancel _ _⟩⟩
  exact Set.mem_singleton β

end Unity.RowSpace
end
