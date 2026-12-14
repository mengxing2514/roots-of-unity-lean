module

public import UnityRelations.RowSpacePeel

/-!
# Passing from indexed tuples to unordered rows
-/

@[expose] public section

noncomputable section
namespace Unity.RowSpace
open scoped Classical
open Finset
variable {m : ℕ} {W : Submodule ℚ ℂ} {ι : Type*}

theorem total_map (I : Finset ι) (z : ι → ℂ) (c : ι → ℚ) :
    total (I.val.map fun i => (z i, c i)) = ∑ i ∈ I, c i • z i := by
  rw [total,Multiset.map_map,sum_eq_multiset_sum]
  rfl

/-- Equal roots at different indices are kept with their multiplicities. -/
theorem row_of_finset (I : Finset ι) (z : ι → ℂ) (c : ι → ℚ)
    (hm : ∀ i ∈ I, z i ^ m = 1) (hw : (∑ i ∈ I, c i • z i) ∈ W)
    (hf : ∀ J ⊆ I, J.Nonempty → (∑ i ∈ J, c i • z i) ≠ 0) :
    Row m W (I.val.map z) := by
  let p := fun i => (z i,c i)
  refine ⟨?_, I.val.map p,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
    exact hm i hi
  · rw [Multiset.map_map]
    rfl
  · rw [show total (I.val.map p) = _ from total_map I z c]
    exact hw
  · intro T hT hn
    obtain ⟨U,V,hUV,hU⟩ := split_map p hT
    have hle : U ≤ I.val := hUV.symm ▸ le_self_add
    let J : Finset ι := ⟨U,Multiset.nodup_of_le hle I.nodup⟩
    have hJ : J.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro h
      have he : U = 0 := val_eq_zero.mpr h
      exact hn (by rw [← hU,he,Multiset.map_zero])
    have htotal : total T = ∑ i ∈ J, c i • z i := hU ▸ total_map J z c
    rw [htotal]
    exact hf J (val_le_iff.mp hle) hJ

theorem row_of_tuple [Fintype ι] (z : ι → ℂ) (c : ι → ℚ)
    (hm : ∀ i, z i ^ m = 1) (hw : (∑ i, c i • z i) ∈ W)
    (hf : ∀ J : Finset ι, J.Nonempty → (∑ i ∈ J, c i • z i) ≠ 0) :
    Row m W (Finset.univ.val.map z) :=
  row_of_finset Finset.univ z c (fun i _ => hm i) hw (fun J _ => hf J)

end Unity.RowSpace
end
