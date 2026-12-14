module

public import LrrCompat.InvariantCovol
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! The coordinate matrix of an orthogonal lattice projection and its
duality. This is independent of the eventual prime-axis indexing. -/

namespace QL.CoordinateProjector

open Euclid Matrix Submodule InnerProductSpace
open scoped BigOperators Pointwise

variable {I : Type} [Fintype I]

abbrev E (I : Type*) := EuclideanSpace ℝ I

noncomputable def coordBasis : Module.Basis I ℝ (E I) := (EuclideanSpace.basisFun I ℝ).toBasis

noncomputable def integers : Submodule ℤ (E I) := spannedLattice (coordBasis (I := I))

theorem integers_lat : IsDiscreteLattice (integers (I := I)) := isLat_span (coordBasis (I := I)).linearIndependent

theorem integers_dual : dual (integers (I := I)) = integers (I := I) :=
  dual_span_of_orthonormal (EuclideanSpace.basisFun I ℝ).orthonormal

theorem integers_full : linearSpan (integers (I := I)) = ⊤ := by
  unfold integers spannedLattice
  rw [linearSpan,span_span_of_tower, (coordBasis (I := I)).span_eq]

noncomputable def permutation (e : I ≃ I) : (E I) ≃ₗᵢ[ℝ] E I :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

theorem permutation_coords (e : I ≃ I) (v : (E I)) (i : I) :
    permutation e v (e i) = v i := by
  simp [permutation,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft']

section
variable [DecidableEq I]

theorem permutation_basis (e : I ≃ I) (i : I) :
    permutation e (coordBasis i) = coordBasis (e i) := by
  change permutation e (EuclideanSpace.basisFun I ℝ i) = EuclideanSpace.basisFun I ℝ (e i)
  rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
  exact EuclideanSpace.piLpCongrLeft_single (𝕜 := ℝ) e i 1

noncomputable def mat (W : Submodule ℝ (E I)) : Matrix I I ℝ :=
  LinearMap.toMatrix coordBasis coordBasis W.starProjection.toLinearMap

theorem mat_apply (W : Submodule ℝ (E I)) (i j : I) :
    mat W i j = (W.starProjection (coordBasis j)) i := by
  simp [mat,LinearMap.toMatrix_apply,coordBasis,EuclideanSpace.basisFun_repr]

theorem mat_mulVec (W : Submodule ℝ (E I)) (x : (E I)) (i : I) :
    (mat W *ᵥ fun j => x j) i = (W.starProjection x) i := by
  have h := LinearMap.toMatrix_mulVec_repr coordBasis coordBasis W.starProjection.toLinearMap x
  have hr (a : E I) : (⇑(coordBasis.repr a)) = fun j => a j := by
    funext j
    exact ((EuclideanSpace.basisFun I ℝ).coe_toBasis_repr_apply a j).trans
      (EuclideanSpace.basisFun_repr I ℝ a j)
  change (mat W *ᵥ ⇑(coordBasis.repr x)) = ⇑(coordBasis.repr (W.starProjection x)) at h
  rw [hr x] at h
  have H := congrFun h i
  rw [hr (W.starProjection x)] at H
  exact H

theorem mat_idempotent (W : Submodule ℝ (E I)) : mat W * mat W = mat W := by
  unfold mat
  rw [← LinearMap.toMatrix_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)

theorem mat_equivariant (W : Submodule ℝ (E I)) (e : I ≃ I)
    (hinv : W.map (permutation e).toLinearEquiv.toLinearMap = W) (i j : I) :
    mat W (e i) (e j) = mat W i j := by
  have h := (permutation e).toLinearIsometry.map_starProjection' W (coordBasis j)
  change permutation e (W.starProjection (coordBasis j)) =
    (W.map (permutation e).toLinearEquiv.toLinearMap).starProjection
      (permutation e (coordBasis j)) at h
  simp only [hinv,permutation_basis] at h
  rw [mat_apply,mat_apply,← h,permutation_coords]

end

/-- Primitive self-dual orthogonal projection identity. -/
theorem dual_eq_projected {M : Submodule ℤ (E I)} (hM : IsSaturated M (integers (I := I))) :
    dual M = linearImage (linearSpan M).starProjection.toLinearMap (integers (I := I)) := by
  let Z := integers (I := I)
  have hZ := integers_lat (I := I)
  have hd := hM.along_ann hZ
  have ha : linearSpan (ann Z M) = (linearSpan M)ᗮ := by
    rw [← dual_along hM.le, (hM.isLat_along hZ).linearSpan_dual,
      sp_along M Z hM.le, integers_full, top_inf_eq]
  rw [← hd, integers_dual, quotientLattice]
  change linearImage ((linearSpan (ann Z M))ᗮ).starProjection.toLinearMap _ = _
  simp only [ha,orthogonal_orthogonal]

end QL.CoordinateProjector
