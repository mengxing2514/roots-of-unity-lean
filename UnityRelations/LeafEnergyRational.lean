module

public import UnityRelations.LeafEnergyInteger
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Passing from finite integer lattices to rational vector spaces

It suffices to work in the integer span of the finite set. Taking
rational spans of the differences leaves the rank unchanged.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Submodule Module
open scoped Classical Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem int_torsion_free (V : Type*) [AddCommGroup V] [Module ℚ V] :
    IsTorsionFree ℤ V := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r m h
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  simpa using smul_eq_zero.mp h

theorem rational_piece (B : Finset V) (hne : B.Nonempty) {K : ℝ}
    (hk : ((B - B).card : ℝ) ≤ K * B.card) :
    ∃ Y : Finset V, Y ⊆ B ∧ K ^ (-17 : ℝ) * B.card ≤ (Y.card : ℝ) ∧
      (finrank ℚ (span ℚ ((Y - Y : Finset V) : Set V)) : ℝ) ≤
        (40 / Real.log 2) * Real.log K := by
  let _ := int_torsion_free V
  let _ : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let L := span ℤ (B : Set V)
  let A := L.subtype ⁻¹' (B : Set V)
  have hinj : Function.Injective L.subtype := Subtype.val_injective
  have him : L.subtype '' A = (B : Set V) := by
    apply Set.image_preimage_eq_of_subset
    intro x hx
    exact ⟨⟨x, subset_span hx⟩, rfl⟩
  have hfin : A.Finite := B.finite_toSet.preimage hinj.injOn
  let _ : Finite A := hfin
  have ha : A.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, subset_span hx⟩, hx⟩
  have hcard : Nat.card A = B.card := by
    rw [← Nat.card_image_of_injOn (s := A) hinj.injOn, him,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdiff : Nat.card (A - A) = (B - B).card := by
    rw [← Nat.card_image_of_injOn (s := A - A) hinj.injOn, Set.image_sub, him,
      ← Finset.coe_sub, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hsmall : (Nat.card (A - A) : ℝ) ≤ K * Nat.card A := by rwa [hcard, hdiff]
  obtain ⟨Y, hy, hcount, hrank⟩ := integer_piece ha hsmall
  have hfy := (hfin.subset hy).image L.subtype
  let F := hfy.toFinset
  have hco : (F : Set V) = L.subtype '' Y := hfy.coe_toFinset
  have hcf : Nat.card Y = F.card := by
    rw [← Nat.card_image_of_injOn (s := Y) hinj.injOn, ← hco,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro y h
    have hu : y ∈ L.subtype '' Y := hco ▸ (show y ∈ (F : Set V) from h)
    change y ∈ (B : Set V)
    rw [← him]
    exact Set.image_mono hy hu
  · rwa [hcard, hcf] at hcount
  · rw [Submodule.finrank_span_eq_finrank_span ℤ ℚ, Finset.coe_sub, hco, ← Set.image_sub,
      ← map_span, finrank_map_subtype_eq]
    exact hrank

end Unity.LeafEnergy
end
