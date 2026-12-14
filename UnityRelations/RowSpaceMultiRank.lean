module

public import UnityRelations.RowSpaceMultiDefs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension used by a row

The image under the current coordinate projection pays for counting
the row. After the row is fixed, its span has dimension at most its
length. Summing this inequality telescopes over all coordinates.
-/

@[expose] public section

noncomputable section
namespace Unity.RowSpace
open scoped Classical
open Module Submodule
variable {I : Type*} (W : Submodule ℚ (I → ℂ)) [Module.Finite ℚ W]

instance targets_finite (i : I) : Module.Finite ℚ (targets W i) := by
  unfold targets
  infer_instance

instance narrow_finite (i : I) (T : Multiset ℂ) : Module.Finite ℚ (narrow W i T) := by
  unfold narrow
  infer_instance

theorem targets_rank (i : I) :
    finrank ℚ (targets W i) +
      finrank ℚ (W ⊓ LinearMap.ker (LinearMap.proj i : (I → ℂ) →ₗ[ℚ] ℂ) :
        Submodule ℚ (I → ℂ)) = finrank ℚ W := by
  let p : (I → ℂ) →ₗ[ℚ] ℂ := LinearMap.proj i
  have h := (p.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq W _, Submodule.map_comap_subtype] at h
  exact h

theorem narrow_rank (i : I) (T : Multiset ℂ) :
    finrank ℚ (targets W i) + finrank ℚ (narrow W i T) ≤ finrank ℚ W + T.card := by
  let p : (I → ℂ) →ₗ[ℚ] ℂ := LinearMap.proj i
  have hk : (narrow W i T ⊓ p.ker : Submodule ℚ (I → ℂ)) ≤ W ⊓ p.ker :=
    inf_le_inf_right _ inf_le_left
  have hk' := Submodule.finrank_mono hk
  have hmap : targets (narrow W i T) i ≤ span ℚ (T.toFinset : Set ℂ) :=
    Submodule.map_le_iff_le_comap.mpr inf_le_right
  have hi : finrank ℚ (targets (narrow W i T) i) ≤ T.card :=
    (Submodule.finrank_mono hmap).trans
      ((finrank_span_finset_le_card (R := ℚ) T.toFinset).trans T.toFinset_card_le)
  have h₁ := targets_rank W i
  have h₂ := targets_rank (narrow W i T) i
  unfold p at hk'
  omega

theorem join_rank (β : I → ℂ) :
    finrank ℚ (W ⊔ span ℚ {β} : Submodule ℚ (I → ℂ)) ≤ finrank ℚ W + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (span ℚ {β})
  have hb : finrank ℚ (span ℚ {β}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℚ) ({β} : Set (I → ℂ))
  omega

end Unity.RowSpace
end
