module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-! A half-open orthogonal-box packing estimate in the dimension needed
for squarefree prime prefixes. No covering lattice or Voronoi estimate is used. -/

namespace Unity.BoxPacking

open Finset MeasureTheory MeasureTheory.Measure Real
open scoped BigOperators Nat Function
noncomputable section

variable {J : Type*} [Fintype J]

private def box (w : J → ℝ) (x : EuclideanSpace ℝ J) :
    Set (EuclideanSpace ℝ J) :=
  {z | ∀ j, x j - w j / 2 ≤ z j ∧ z j < x j + w j / 2}

private theorem measurableBox (w : J → ℝ) (x : EuclideanSpace ℝ J) :
    MeasurableSet (box w x) := by
  have h : box w x =
      (WithLp.ofLp : EuclideanSpace ℝ J → J → ℝ) ⁻¹'
        Set.pi Set.univ (fun j => Set.Ico (x j - w j / 2) (x j + w j / 2)) := by
    ext z
    simp [box, Set.mem_pi]
  rw [h]
  exact (MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 _).measurable

private theorem volumeBox (w : J → ℝ) (x : EuclideanSpace ℝ J) :
    volume (box w x) = ∏ j, ENNReal.ofReal (w j) := by
  rw [← (PiLp.volume_preserving_toLp J).measure_preimage (measurableBox w x).nullMeasurableSet]
  have h : WithLp.toLp 2 ⁻¹' box w x =
      Set.pi Set.univ (fun j => Set.Ico (x j - w j / 2) (x j + w j / 2)) := by
    ext z
    simp [box, Set.mem_pi]
  rw [h, volume_pi_Ico]
  apply prod_congr rfl
  intro j _
  congr 1
  ring

omit [Fintype J] in
private theorem disjointBox (w : J → ℝ) {x y : EuclideanSpace ℝ J}
    (h : ∃ j, w j ≤ |x j - y j|) : Disjoint (box w x) (box w y) := by
  obtain ⟨j, hj⟩ := h
  refine Set.disjoint_left.mpr ?_
  intro z hx hy
  obtain ⟨h₁, h₂⟩ := hx j
  obtain ⟨h₃, h₄⟩ := hy j
  have : |x j - y j| < w j := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hj) this

private theorem normBox (w : J → ℝ) (hle : ∀ j, w j ≤ 1)
    {x z : EuclideanSpace ℝ J} (hz : z ∈ box w x) : ‖z - x‖ ≤ sqrt (Fintype.card J) / 2 := by
  have hcoord (j : J) : |(z - x) j| ≤ (1 : ℝ) / 2 := by
    obtain ⟨h₁, h₂⟩ := hz j
    apply abs_le.mpr
    change -(1 / 2 : ℝ) ≤ z j - x j ∧ z j - x j ≤ 1 / 2
    exact ⟨by linarith [hle j], by linarith [hle j]⟩
  rw [EuclideanSpace.norm_eq, ← show sqrt (4 : ℝ) = 2 by rw [← show (2 : ℝ)^2 = 4 by norm_num, sqrt_sq (by norm_num)], ← sqrt_div (Nat.cast_nonneg (Fintype.card J))]
  apply sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : J, (1 : ℝ) / 4 := by
      apply sum_le_sum
      intro j _
      rw [Real.norm_eq_abs]
      simpa only [div_pow, one_pow, show (2 : ℝ)^2 = 4 by norm_num] using
        (pow_le_pow_left₀ (abs_nonneg ((z - x) j)) (hcoord j) 2)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

/-- Disjoint centered half-open boxes with coordinate widths at most one.
The separation condition holds, for example, on a unit upper-triangular
integer lattice after rescaling the axes by the box widths. -/
theorem packing {I : Type*} [Fintype I] {w : J → ℝ}
    (wpos : ∀ j, 0 < w j) (wle : ∀ j, w j ≤ 1) (x : I → EuclideanSpace ℝ J)
    {R : ℝ} (hx : ∀ i, ‖x i‖ ≤ R)
    (hsep : ∀ i j, i ≠ j → ∃ k, w k ≤ |x i k - x j k|) :
    (Fintype.card I : ℝ) * ∏ j, w j ≤
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ J) (R + sqrt (Fintype.card J) / 2))).toReal := by
  classical
  let B (i : I) := box w (x i)
  have hpair : Pairwise (Disjoint on B) := fun i j h => disjointBox w (hsep i j h)
  have hsub : ⋃ i, B i ⊆ Metric.closedBall (0 : EuclideanSpace ℝ J) (R + sqrt (Fintype.card J) / 2) := by
    intro z hz
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
    have hh := normBox w wle (x := x i) hzi
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖z‖ = ‖(z - x i) + x i‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x i‖ + ‖x i‖ := norm_add_le _ _
      _ ≤ _ := by linarith [hx i]
  have hv := measure_mono (μ := volume) hsub
  rw [measure_iUnion hpair (fun i => measurableBox w (x i))] at hv
  simp only [B, volumeBox, tsum_fintype, sum_const, card_univ, nsmul_eq_mul] at hv
  have ht : volume (Metric.closedBall (0 : EuclideanSpace ℝ J) (R + sqrt (Fintype.card J) / 2)) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hpack := ENNReal.toReal_mono ht hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_prod] at hpack
  simpa only [ENNReal.toReal_ofReal (wpos _).le] using hpack

/-- An explicit upper bound, with a constant independent of the dimension.
The even dimension is automatic once the prefix contains 3. -/
theorem ballVolume_even {k : ℕ} (hk : 0 < k) (hd : Fintype.card J = 2 * k)
    (R : ℝ) (hR : 0 ≤ R) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ J) R)).toReal ≤
      (Real.pi * exp 1 * (R ^ 2 / (k : ℝ))) ^ k := by
  have hd' : 0 < Fintype.card J := by omega
  let : Nonempty J := Fintype.card_pos_iff.mp hd'
  let : Nontrivial (EuclideanSpace ℝ J) := inferInstance
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkR : (0 : ℝ) < k := by positivity
  rw [InnerProductSpace.volume_closedBall_of_dim_even (k := k) (by simpa using hd), finrank_euclideanSpace,
    hd, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ k / (k ! : ℕ))]
  have hF : ((k : ℝ) / exp 1) ^ k ≤ (k ! : ℕ) := by
    calc
      _ ≤ sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / exp 1) ^ k := by
        apply le_mul_of_one_le_left (by positivity)
        apply (Real.le_sqrt' (by norm_num : (0 : ℝ) < 1)).mpr
        nlinarith [Real.two_le_pi, mul_nonneg (show 0 ≤ Real.pi - 2 by linarith [Real.two_le_pi])
          (show 0 ≤ (k : ℝ) - 1 by linarith)]
      _ ≤ _ := Stirling.le_factorial_stirling k
  calc
    _ = (R ^ 2 * Real.pi) ^ k / (k ! : ℕ) := by rw [pow_mul, mul_pow, mul_div_assoc]
    _ ≤ (R ^ 2 * Real.pi) ^ k / ((k : ℝ) / exp 1) ^ k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hF
    _ = _ := by rw [← div_pow]; congr 1; field_simp

end
end Unity.BoxPacking
