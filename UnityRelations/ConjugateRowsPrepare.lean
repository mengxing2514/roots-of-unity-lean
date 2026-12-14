module

public import UnityRelations.ConjugateRowsDefs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Enlarging a prescribed independent family only by the dimension of a
given rational subspace. Intersecting with the cyclotomic field first
allows every subsequent coordinate to be conjugated.
-/

@[expose] public section
noncomputable section

namespace Unity.ConjugateRows
open Unity.FieldAxes Submodule Module

theorem prepare {m u : ℕ} [NeZero m] (W : Submodule ℚ ℂ) [Module.Finite ℚ W]
    (z : Fin u → ℂ) (hz : ∀ i, z i ^ m = 1) (hi : LinearIndependent ℚ z) :
    ∃ r : ℕ, u ≤ r ∧ r ≤ u + finrank ℚ W ∧
      ∃ (x : Fin r → F m) (e : Fin u ↪ Fin r), LinearIndependent ℚ x ∧
        (∀ i, (x (e i) : ℂ) = z i) ∧
        ∀ w : ℂ, w ∈ W → w ∈ F m → w ∈ span ℚ (Set.range (fun i => (x i : ℂ))) := by
  classical
  let D := (F m).toSubalgebra.toSubmodule
  let Z := span ℚ (Set.range z)
  let U := Z ⊔ (W ⊓ D)
  let _ : Module.Finite ℚ Z := Module.Finite.span_of_finite ℚ (Set.finite_range z)
  have hZD : Z ≤ D := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_F (hz i)
  have hUD : U ≤ D := sup_le hZD inf_le_right
  have hzU : Set.range z ⊆ (U : Set ℂ) :=
    fun _ h => (show Z ≤ U from le_sup_left) (subset_span h)
  obtain ⟨B, hBU, hzB, hUB, hB⟩ := exists_linearIndepOn_id_extension hi.linearIndepOn_id hzU
  have hspan : span ℚ B = U := le_antisymm (span_le.mpr hBU) hUB
  let v : B → F m := fun b => ⟨b.val, hUD (hBU b.property)⟩
  have hv : LinearIndependent ℚ v := LinearIndependent.of_comp D.subtype hB
  let _ : Module.Finite ℚ (F m) := Module.finite_of_finrank_pos
    (by rw [finrank_F (NeZero.pos m)]; exact Nat.totient_pos.mpr (NeZero.pos m))
  let _ : Finite B := hv.finite
  let _ := Fintype.ofFinite B
  let r := Fintype.card B
  let a : Fin r ≃ B := (Fintype.equivFin B).symm
  let x := v ∘ a
  let e : Fin u ↪ Fin r :=
    ⟨fun i => a.symm ⟨z i, hzB (Set.mem_range_self i)⟩,
      fun _ _ he => hi.injective (congrArg Subtype.val (a.symm.injective he))⟩
  have he (i : Fin u) : (x (e i) : ℂ) = z i :=
    congrArg Subtype.val (a.apply_symm_apply ⟨z i, hzB (Set.mem_range_self i)⟩)
  have hrange : Set.range (fun i => (x i : ℂ)) = B := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact (a i).property
    · intro h
      exact ⟨a.symm ⟨w, h⟩, by simp [x, v]⟩
  have hr : finrank ℚ U = r := by
    have hl : LinearIndependent ℚ (fun i => (x i : ℂ)) :=
      (show LinearIndependent ℚ ((↑) : B → ℂ) from hB).comp a a.injective
    rw [← hspan, ← hrange, finrank_span_eq_card hl, Fintype.card_fin]
  refine ⟨r, ?_, ?_, x, e, hv.comp _ a.injective, he, ?_⟩
  · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  · rw [← hr]
    apply (Submodule.finrank_add_le_finrank_add_finrank Z (W ⊓ D)).trans
    have hz' : finrank ℚ Z = u := (finrank_span_eq_card hi).trans (Fintype.card_fin _)
    rw [hz']
    exact Nat.add_le_add_left (Submodule.finrank_mono inf_le_left) _
  · intro w hw hd
    rw [hrange, hspan]
    exact (show W ⊓ D ≤ U from le_sup_right) ⟨hw, hd⟩

theorem coords_of_mem {m r : ℕ} [NeZero m] {ι : Type} [Fintype ι]
    {W : Submodule ℚ ℂ} {x : Fin r → F m}
    (hw : ∀ w : ℂ, w ∈ W → w ∈ F m → w ∈ span ℚ (Set.range (fun i => (x i : ℂ))))
    (z : ι → ℂ) (hz : ∀ i, z i ^ m = 1) (c : ι → ℚ)
    (h : (∑ i, (c i : ℂ) * z i) ∈ W) :
    ∃ t : Fin r → ℚ, ∀ a : (ZMod m)ˣ, (∑ i, (c i : ℂ) * z i ^ (a : ZMod m).val) =
      ∑ j, (t j : ℂ) * matrix x a j :=
  exists_coords x z hz c (hw _ h (sum_mem z hz c))

end Unity.ConjugateRows
