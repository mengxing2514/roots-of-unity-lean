module

public import UnityRelations.LeafTuplesDefs

/-! Counting the indices whose row sums lie in a given affine space. -/

@[expose] public section
noncomputable section
namespace Unity.LeafTuples
open Unity.MiddleScan Finset Module
open scoped Classical

private def rationalize (z : Letter) : ℂ × ℚ := (z.1, z.2)

private theorem total_eq (M : Row) :
    RowSpace.total (M.map rationalize) = value M := by
  simp only [RowSpace.total, value, Multiset.map_map, Function.comp_def, rationalize,
    Rat.smul_def, Rat.cast_intCast]

private theorem keep_nonzero {M : Row} (h : NoZero M) :
    RowSpace.NoZero (M.map rationalize) := by
  intro T ht hn
  obtain ⟨U, V, he, rfl⟩ := RowSpace.split_map rationalize ht
  rw [total_eq]
  exact h U (he.symm ▸ le_self_add) (fun hU => hn (by rw [hU, Multiset.map_zero]))

variable {α : Type*} {ι : Type} [Fintype ι] {d H m : ℕ} {B ρ : ℝ}

theorem rows_at (L : α → ι → Row) (x : α) (h : LeafHeavy.Valid d H m (L x))
    (hz : ∀ i, NoZero (L x i)) (c : ι → ℂ) (W : Submodule ℚ (ι → ℂ))
    (hx : rowSums L x - c ∈ W) :
    RowSpace.RowsAt d W c (Rts L x) := by
  refine ⟨fun i => (L x i).map rationalize, ?_, ?_, fun i => keep_nonzero (hz i), ?_⟩
  · intro i
    rw [Multiset.map_map]
    rfl
  · intro i z hzi
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hzi
    exact h.root i p hp
  · simp only [total_eq]
    exact hx

variable [Fintype α] [Nonempty α]

theorem affine_bound (hR : RowSpace.Bound B d ρ) (hB : 1 ≤ B) (hρ : 1 ≤ ρ)
    (L : α → ι → Row) (hL : ∀ x, LeafHeavy.Valid d H m (L x))
    (w : ι → ℕ) (hw : ∀ x i, (L x i).card = w i)
    (hz : ∀ x i, NoZero (L x i)) (hinj : Function.Injective (Rts L))
    (c : ι → ℂ) (W : Submodule ℚ (ι → ℂ)) [Module.Finite ℚ W] :
    ((univ.filter (fun x => rowSums L x - c ∈ W)).card : ℝ) ≤
      B ^ (finrank ℚ W + 1 + 2 * m) * ρ ^ m := by
  let S := univ.filter (fun x => rowSums L x - c ∈ W)
  let F := S.image (Rts L)
  have hc : F.card = S.card := card_image_of_injective _ hinj
  have hm : (∑ i, w i) = m := by
    obtain ⟨x⟩ := ‹Nonempty α›
    exact (Finset.sum_congr rfl (fun i _ => (hw x i).symm)).trans (hL x).total
  have hf (T) (ht : T ∈ F) : (∀ i, (T i).card = w i) ∧ RowSpace.RowsAt d W c T := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact ⟨fun i => (Multiset.card_map _ _).trans (hw x i),
      rows_at L x (hL x) (hz x) c W (mem_filter.mp hx).2⟩
  have hb := hR.multi_affine hB (zero_le_one.trans hρ) W c w F hf
  rw [hm, hc] at hb
  exact hb

end Unity.LeafTuples
end
