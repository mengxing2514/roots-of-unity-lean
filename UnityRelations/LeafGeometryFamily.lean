module

public import UnityRelations.LeafGeometryCoordinates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Sparse arrays indexed by the original family of row sums -/

@[expose] public section
noncomputable section
namespace Unity.LeafGeometry
open Finset CyclotomicSlice Submodule
open scoped Classical

variable {n d : ℕ}

/-- The point attached to a member of the family only needs one integer
representative. Distinct members are separated by one of the row sums. -/
structure Family (α : Type) (n d : ℕ) (E : ℝ) (z : ℂ) where
  c : α → Array n d
  active : Finset (Coord n)
  outside : ∀ x i, i ∉ active → c x i = 0
  weight : ∀ x, weighted (c x) = z
  energy : ∀ x, (∑ i, ∑ j, (c x i j : ℝ)^2) ≤ E
  separates : ∀ x y, (∀ i, PrimeCycle.total (axes d) (c x i) =
    PrimeCycle.total (axes d) (c y i)) → x = y

theorem prepare {ι : Type} [Fintype ι] [Fintype (R d)]
    (hn : Squarefree n) (hd : Squarefree d) (g : ι → ℂ)
    (hgi : Function.Injective g) (hg : ∀ i, g i ^ n = 1)
    (A : Finset (ι → ℂ)) (z : ℂ) (hz : ∀ v ∈ A, ∑ i, g i * v i = z)
    (E : ℝ) (hE : ∀ v ∈ A, ∃ a : ι → R d → ℤ, (∀ i, v i = ∑ x, (a i x : ℂ) * (x : ℂ)) ∧
      (∑ i, ∑ x, (a i x : ℝ)^2) ≤ E) :
    ∃ F : Family (↥A) n d E z, F.active.card = Fintype.card ι := by
  obtain ⟨e,he⟩ := encode_high hn g hgi hg
  choose a ha hb using fun v : ↥A => hE v v.property
  let F : Family (↥A) n d E z := {
    c := fun x => expand hd e (a x)
    active := univ.map e
    outside := fun x i hi => expand_off hd e _ i (by
      rintro ⟨j,rfl⟩
      exact hi (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
    weight := fun x => (expand_weighted hd e g x.val he (a x) (ha x)).trans (hz x x.property)
    energy := fun x => (expand_energy hd e (a x)).trans_le (hb x)
    separates := by
      intro x y h
      apply Subtype.ext
      funext i
      exact (ha x i).trans (((expand_row hd e (a x) i).symm.trans
        ((h (e i)).trans (expand_row hd e (a y) i))).trans (ha y i).symm) }
  exact ⟨F,by simp [F]⟩

def supported {I : Type} [Fintype I] (S : Finset I) : Submodule ℝ (EuclideanSpace ℝ I) :=
  Submodule.span ℝ (↑(S.image (EuclideanSpace.basisFun I ℝ)) : Set (EuclideanSpace ℝ I))

theorem supported_rank {I : Type} [Fintype I] (S : Finset I) :
    Module.finrank ℝ (supported S) ≤ S.card :=
  (finrank_span_finset_le_card _).trans card_image_le

theorem mem_supported {I : Type} [Fintype I] (S : Finset I) (w : EuclideanSpace ℝ I)
    (hw : ∀ i, i ∉ S → w i = 0) : w ∈ supported S := by
  have h : ∑ i, w i • EuclideanSpace.basisFun I ℝ i = w := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun I ℝ).sum_repr w
  rw [← h]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : i ∈ S
  · exact Submodule.smul_mem _ _ (subset_span (mem_image_of_mem _ hi))
  · rw [hw i hi,zero_smul]
    exact Submodule.zero_mem _

end Unity.LeafGeometry
end
