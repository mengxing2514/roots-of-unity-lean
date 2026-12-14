module

public import UnityRelations.LeafGeometryFamily
public import UnityRelations.RoughCorrelations
import Mathlib.Tactic.Ring

/-! # Recovering low row sums from orthogonal projections -/

@[expose] public section
noncomputable section
namespace Unity.LeafGeometry
open Finset CyclotomicSlice CyclotomicBox CyclotomicLattice CyclotomicGram RoughRowKernel
open QL QL.Euclid QL.CoordinateProjector QL.CoordinateReduction QL.TensorLift
open scoped Classical InnerProductSpace

variable {n d : ℕ}

theorem total_of_projection_zero (c : Coord d → ℤ)
    (hc : CyclotomicProjected.projection (axes d) (intCoord c) = 0) :
    PrimeCycle.total (axes d) c = 0 := by
  have hp (p : ↥d.primeFactors) : 0 < axes d p := by
    have := (axes_prime p).two_le
    omega
  have hpos : 0 < ∏ p, (axes d p : ℝ) :=
    prod_pos (fun p _ => Nat.cast_pos.mpr (hp p))
  have hrow (x : Coord d) : ∑ y, gram (axes d) x y * (c y : ℝ) = 0 := by
    have h := congrArg (fun v : V (axes d) => v x) hc
    rw [CyclotomicProjected.projection_coordinate] at h
    change (CyclotomicProjected.denom (axes d))⁻¹ *
      (∑ y, whole (axes d) x y * (c y : ℝ)) = 0 at h
    have h' := (mul_eq_zero.mp h).resolve_left
      (inv_ne_zero (CyclotomicProjected.denom_pos (axes d)).ne')
    simp_rw [RoughCorrelations.whole_gram _ hp, mul_assoc, ← mul_sum] at h'
    exact (mul_eq_zero.mp h').resolve_left hpos.ne'
  have hnorm : ‖RoughEmbedding.vector (axes d) c‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,RoughEmbedding.vector_inner _ hp]
    apply sum_eq_zero
    intro x _
    rw [← mul_zero (c x : ℝ),← hrow x,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  by_contra h
  have hlow := RoughEmbedding.vector_lower _ axes_prime axes_coprime h
  have hbad : (1 : ℝ) ≤ 0 := by
    simpa only [one_pow,hnorm] using pow_le_pow_left₀ (by norm_num) hlow 2
  exact (not_le_of_gt zero_lt_one) hbad

abbrev Space (n d : ℕ) := CyclotomicMixed.T (axes n) (axes d)
def point (c : Array n d) : Space n d := projected (axes n) (axes d) c

theorem point_sub (c b : Array n d) : point (c-b) = point c - point b :=
  projected_sub _ _ _ _

theorem point_diff (hc : n.Coprime d) (c b : Array n d) (h : weighted c = weighted b) :
    point c - point b ∈ CyclotomicMixed.mixed (axes n) (axes d) := by
  rw [← point_sub]
  exact projected_mixed _ _ _ both_prime (both_coprime hc)
    (show weighted (c-b) = 0 by rw [weighted_sub,h,sub_self])

theorem point_eq_row (c b : Array n d) (h : point c = point b) (i : Coord n) :
    PrimeCycle.total (axes d) (c i) = PrimeCycle.total (axes d) (b i) := by
  have hh : point (c-b) = 0 := by rw [point_sub,h,sub_self]
  have hz : CyclotomicProjected.projection (axes d) (intCoord ((c-b) i)) = 0 := by
    apply WithLp.ofLp_injective 2
    funext j
    exact congrArg (fun v : Space n d => v (i,j)) hh
  have he := total_of_projection_zero (d := d) _ hz
  simpa only [PrimeCycle.total,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib,
    sub_eq_zero] using he

theorem point_norm_sq (c : Array n d) :
    ‖point c‖^2 ≤ ∑ i, ∑ x, (c i x : ℝ)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  let v : V (axes d) := intCoord (c i)
  have h := (CyclotomicProjected.space (axes d)).norm_starProjection_apply_le v
  change ‖((CyclotomicProjected.space (axes d)).starProjection.toLinearMap) v‖ ≤ ‖v‖ at h
  rw [← CyclotomicProjected.projection_eq] at h
  have h' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h'
  exact h'

variable {α : Type} {E : ℝ} {z : ℂ}

theorem Family.inj (F : Family α n d E z) :
    Function.Injective (fun x => point (F.c x)) :=
  fun x y h => F.separates x y (point_eq_row _ _ h)

theorem Family.mem (F : Family α n d E z) (x : α) :
    point (F.c x) ∈ supported (F.active ×ˢ (univ : Finset (Coord d))) := by
  apply mem_supported
  rintro ⟨i,j⟩ hij
  have hi : i ∉ F.active := fun he => hij (mem_product.mpr ⟨he,mem_univ _⟩)
  change CyclotomicProjected.projection (axes d) (intCoord (F.c x i)) j = 0
  rw [F.outside x i hi]
  have hzero : intCoord (0 : Coord d → ℤ) = 0 := by
    apply WithLp.ofLp_injective 2
    funext k
    exact Int.cast_zero
  rw [hzero,map_zero]
  rfl

end Unity.LeafGeometry
end
