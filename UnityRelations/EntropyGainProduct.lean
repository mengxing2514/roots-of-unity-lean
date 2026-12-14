module

public import UnityRelations.EntropyGainDefs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! From one affine section to arbitrary products by projection and fibre
decomposition. All dimensions use integral spans of differences. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise

namespace Unity.EntropyGain

variable {E F G : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]

theorem dimension_image [DecidableEq F] (f : E →ₗ[ℤ] F) (S : Finset E) :
    dimension (S.image f) = Module.finrank ℤ ((vectorSpan ℤ (S : Set E)).map f) := by
  rw [dimension, coe_image]
  have hmap : (vectorSpan ℤ (S : Set E)).map f = vectorSpan ℤ (f '' (S : Set E)) :=
    f.toAffineMap.map_vectorSpan
  rw [hmap]

/-- Only one direction of rank-nullity is required over the integers. -/
theorem projection_dimension_le [Module.Finite ℤ E] (f : E →ₗ[ℤ] F) (V : Submodule ℤ E) :
    Module.finrank ℤ (V.map f) + Module.finrank ℤ (V ⊓ f.ker : Submodule ℤ E) ≤
      Module.finrank ℤ V := by
  have h := Module.finrank_quotient_add_finrank_le ((f.domRestrict V).ker)
  rw [LinearEquiv.finrank_eq (f.domRestrict V).quotKerEquivRange, LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict] at h
  change Module.finrank ℤ (V.map f) + Module.finrank ℤ (f.ker.submoduleOf V) ≤
    Module.finrank ℤ V at h
  rwa [LinearEquiv.finrank_eq (f.ker.submoduleOfEquivInf V)] at h

/-- Keep the head projection and project a single fibre onto the remaining
coordinates. The sum of the two dimensions cannot exceed the initial one. -/
theorem fibre_dimension_le [Module.Finite ℤ E] [DecidableEq F] [DecidableEq G]
    (f : E →ₗ[ℤ] F) (g : E →ₗ[ℤ] G) (A : Finset E) (y : F) :
    dimension (A.image f) + dimension ((A.filter (fun x => f x = y)).image g) ≤
      dimension A := by
  let V := vectorSpan ℤ (A : Set E)
  let B := A.filter (fun x => f x = y)
  have hs : vectorSpan ℤ (B : Set E) ≤ V ⊓ f.ker := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, z, hz, rfl⟩
    obtain ⟨hxA, hxy⟩ := mem_filter.mp (show x ∈ B from hx)
    obtain ⟨hzA, hzy⟩ := mem_filter.mp (show z ∈ B from hz)
    refine ⟨vsub_mem_vectorSpan ℤ (s := (A : Set E)) hxA hzA, ?_⟩
    change f (x-z) = 0
    rw [map_sub, hxy, hzy, sub_self]
  rw [dimension_image, dimension_image]
  exact (Nat.add_le_add_left ((Submodule.finrank_map_le g (vectorSpan ℤ (B : Set E))).trans
    (Submodule.finrank_mono hs)) _).trans (projection_dimension_le f V)

/-- Affine mass in arbitrary Cartesian powers from the bound for a single
copy. The fibres may have unequal sizes and unequal affine ranks. -/
theorem affineMass_of_single [Module.Finite ℤ G] {ℓ : G → ℝ} {r : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (single : ∀ S : Finset G, partition S ℓ r ≤ Real.exp (b * dimension S)) :
    AffineMass ℓ r b := by
  classical
  intro n
  induction n with
  | zero =>
    intro A
    have hc : A.card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
    calc
      _ = (A.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hc
      _ ≤ _ := Real.one_le_exp_iff.mpr (mul_nonneg hb (Nat.cast_nonneg _))
  | succ n ih =>
    intro A
    let front : (Fin (n+1) → G) →ₗ[ℤ] G :=
      ⟨⟨fun x => x 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let tail : (Fin (n+1) → G) →ₗ[ℤ] (Fin n → G) :=
      ⟨⟨fun x i => x i.succ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let U := A.image front
    let B y := A.filter (fun x => front x = y)
    let T y := (B y).image tail
    let w (x : G) := Real.exp (-(r : ℝ) * ℓ x)
    let v (x : Fin n → G) := Real.exp (-(r : ℝ) * ∑ i, ℓ (x i))
    let C := b * dimension A - b * dimension U
    have inj (y : G) : Set.InjOn tail (B y : Set (Fin (n+1) → G)) := by
      intro x hx z hz he
      funext i
      refine Fin.cases ?_ (fun j => congrFun he j) i
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    have part (y : G) :
        (∑ x ∈ B y, Real.exp (-(r : ℝ) * ∑ i, ℓ (x i))) = w y * ∑ z ∈ T y, v z := by
      unfold T
      rw [sum_image (inj y), mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have he : x 0 = y := (mem_filter.mp hx).2
      rw [Fin.sum_univ_succ, he, mul_add, Real.exp_add]
      rfl
    have hbound (y : G) : ∑ z ∈ T y, v z ≤ Real.exp C := by
      refine (ih (T y)).trans (Real.exp_le_exp.mpr ?_)
      have hrank : (dimension U : ℝ) + dimension (T y) ≤ dimension A := by
        exact_mod_cast fibre_dimension_le front tail A y
      unfold C
      linarith only [mul_le_mul_of_nonneg_left hrank hb]
    calc
      _ = ∑ y ∈ U, w y * ∑ z ∈ T y, v z := by
        rw [← sum_fiberwise_of_maps_to (s := A) (t := U) (g := front)
          (fun x hx => mem_image_of_mem _ hx)]
        exact sum_congr rfl fun y _ => part y
      _ ≤ ∑ y ∈ U, w y * Real.exp C :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbound y) (Real.exp_pos _).le
      _ = partition U ℓ r * Real.exp C := (sum_mul _ _ _).symm
      _ ≤ Real.exp (b * dimension U) * Real.exp C :=
        mul_le_mul_of_nonneg_right (single U) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add]
        unfold C
        congr 1
        ring

end Unity.EntropyGain
