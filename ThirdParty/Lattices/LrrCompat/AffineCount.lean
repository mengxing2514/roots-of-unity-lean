module

public import LrrCompat.RankGaussian
public import QL.Lattice.Euclid.Volume.Determinant

@[expose] public section

/-! Scaling the rank-linear estimate preserves the exact covolume hypothesis,
and the existing Poisson bound extends the estimate to affine lattice cosets. -/

namespace QL.ReverseMinkowski

open Real Euclid Finset
open scoped BigOperators Pointwise

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V}

noncomputable def rankGaussianConstant : ℝ := 4 / (1 - exp (-π / 200))

theorem gaussianMass_scaled_rank_exp (h : IsDiscreteLattice L) {a s : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hsa : s ≤ a)
    (stable : ∀ W ≤ L, a ^ latticeRank W ≤ covolume W) :
    gaussianMass s (L : Set V) ≤
      exp (rankGaussianConstant * latticeRank L * exp (-π * a ^ 2 / (200 * s ^ 2))) := by
  let L' := a⁻¹ • L
  have sim := h.similar_smul (inv_pos.mpr ha)
  have hL' : IsDiscreteLattice L' := sim.isLat
  have hsL (W : Submodule ℤ V) (hW : W ≤ L') : 1 ≤ covolume W := by
    have hback : a • W ≤ L := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_smul.mp hx
      obtain ⟨z, hz, rfl⟩ := mem_smul.mp (hW hy)
      simpa [smul_smul, ha.ne'] using hz
    have hsW := (hL'.mono hW).similar_smul ha
    have H := stable _ hback
    rw [hsW.rk_eq, hsW.covol_eq] at H
    exact (le_mul_iff_one_le_right (by positivity)).mp H
  have h' := gaussianMass_rank_exp hL' hsL (div_pos hs ha) ((div_le_one ha).mpr hsa)
  have hpow : -π / (200 * (s / a) ^ 2) = -π * a ^ 2 / (200 * s ^ 2) := by
    field_simp
  change gaussianMass (s / a) (L' : Set V) ≤
    exp (rankGaussianConstant * latticeRank L' * exp (-π / (200 * (s / a) ^ 2))) at h'
  rw [sim.rk_eq, hpow] at h'
  refine (show gaussianMass s (L : Set V) = gaussianMass (s / a) (L' : Set V) from ?_).le.trans h'
  have hi := smul_right_injective V (inv_pos.mpr ha).ne'
  calc
    _ = ∑' v : L, gaussianWeight (s / a) (a⁻¹ • (v : V)) := by
      apply tsum_congr
      intro v
      rw [gaussianWeight, gaussianWeight, norm_smul, norm_inv, norm_of_nonneg ha.le]
      congr 1
      field_simp
    _ = _ := (tsum_image (gaussianWeight (s / a)) hi.injOn).symm

/-- Finite counting form, with radius stated as a squared-norm bound. -/
theorem affine_card_le_rank_exp (h : IsDiscreteLattice L) {a s : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hsa : s ≤ a)
    (stable : ∀ W ≤ L, a ^ latticeRank W ≤ covolume W) (c : V) (S : Finset L)
    (B : ℝ) (hB : ∀ v ∈ S, ‖(v : V) + c‖ ^ 2 ≤ B) :
    (S.card : ℝ) ≤ exp (π * B / s ^ 2 +
      rankGaussianConstant * latticeRank L * exp (-π * a ^ 2 / (200 * s ^ 2))) := by
  have hsum : (S.card : ℝ) * exp (-π * (B / s ^ 2)) ≤
      ∑ v ∈ S, gaussianWeight s ((v : V) + c) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v hv
    rw [gaussianWeight, exp_le_exp]
    exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right (hB v hv) (by positivity))
      (by linarith [pi_pos])
  have hcos := (summable_rho h hs c).sum_le_tsum S (fun _ _ => (gaussianWeight_pos ..).le)
  have hbound := hsum.trans (hcos.trans ((rhoCoset_le_rhoSet h hs c).trans
    (gaussianMass_scaled_rank_exp h ha hs hsa stable)))
  refine ((le_div_iff₀ (exp_pos (-π * (B / s ^ 2)))).mpr hbound).trans_eq ?_
  rw [← exp_sub]
  congr 1
  ring

end QL.ReverseMinkowski
