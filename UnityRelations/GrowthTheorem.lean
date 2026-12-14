module

public import UnityRelations.FixedTheorem
public import UnityRelations.GrowthLower

/-!
## Theorem 1.2. The growth of minimal vanishing sums

`N` is the cardinality of the rotation quotient of minimal multisets.
`Mone` counts ordered tuples with the last term fixed at one. The two
numbers arise from different weights on the same finite fibres.
-/

@[expose] public section
noncomputable section

namespace Unity
open Filter Topology

namespace Growth

theorem count_upper (w : Bool) : Upper (count w) := by
  obtain ⟨C, hc⟩ := unit_bound
  exact ⟨C, Nat.cast_nonneg _, fun n _ => count_le_pow hc w n⟩

/-- For either measure the exponential rate is the supremum of all
positive-index roots. -/
theorem count_limit (w : Bool) :
    Tendsto (root (count w)) atTop (𝓝 (rate (count w))) :=
  root_tendsto_of_directions (count_nonneg w) (count_one_le w) (count_upper w)
    (direction_packing w)

/-- The critical series converges even at the reciprocal growth rate. -/
theorem critical_sum (w : Bool) :
    (Summable fun n : ℕ => count w (n+1) * (rate (count w))⁻¹ ^ (n+1)) ∧
      ∑' n : ℕ, count w (n+1) * (rate (count w))⁻¹ ^ (n+1) ≤ 1 :=
  critical_mass_of_directions (count_nonneg w) (count_upper w) (direction_packing w)
    (fun L _ => section_power_dom w L)

/-- Strict lower bound and the comparison of the two finite rates. -/
theorem rate_bounds :
    59/20 < rate (count true) ∧ rate (count true) ≤ rate (count false) :=
  ⟨strict_count_rate true (count_upper true),
    rate_mono (count_nonneg true) (count_nonneg false) (count_upper false)
      (fun n _ => count_le_unweighted true n)⟩

theorem rotation_limit :
    Tendsto (root fun k => (N k : ℝ)) atTop (𝓝 (rate (count false))) :=
  shifted_tendsto (count_nonneg false) (fun _ => Nat.cast_nonneg _)
    (count_limit false) (fun n _ => rotation_bounds n)

theorem ordered_limit :
    Tendsto (root (normalized fun k => (Mone k : ℝ))) atTop (𝓝 (rate (count true))) :=
  ordered_tendsto (count_nonneg true) (fun _ => Nat.cast_nonneg _)
    (count_limit true) (fun n _ => ordered_count n)

end Growth
open Growth

/-- Theorem 1.2, with two explicit little-o errors and both eventual
lower bounds. The finiteness assertions concern the counted types themselves. -/
theorem theorem_1_2 :
    (∀ k : ℕ, Finite (RotationClass k) ∧ Finite (Ordered k)) ∧
    ∃ Lₒ L : ℝ, 59/20 < Lₒ ∧ Lₒ ≤ L ∧
      Tendsto (root fun k => (N k : ℝ)) atTop (𝓝 L) ∧
      Tendsto (root (normalized fun k => (Mone k : ℝ))) atTop (𝓝 Lₒ) ∧
      (∃ e eₒ : ℕ → ℝ,
        Tendsto (fun k => e k / (k : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun k => eₒ k / (k : ℝ)) atTop (𝓝 0) ∧
        ∀ᶠ k : ℕ in atTop,
          (N k : ℝ) = L ^ ((k : ℝ) + e k) ∧
          (Mone k : ℝ) = ((k-1).factorial : ℝ) * Lₒ ^ ((k : ℝ) + eₒ k)) ∧
      ∀ᶠ k : ℕ in atTop, (59/20 : ℝ)^k ≤ N k ∧
        ((k-1).factorial : ℝ) * (59/20 : ℝ)^k ≤ Mone k := by
  obtain ⟨hₒ, hle⟩ := rate_bounds
  refine ⟨fun k => ⟨rotation_finite k, ordered_finite k⟩, rate (count true),
    rate (count false), hₒ, hle, rotation_limit, ordered_limit, ?_, uniform_lower⟩
  have hpos : 1 < rate (count true) := lt_trans (by norm_num) hₒ
  obtain ⟨e, he, hN⟩ := asymptotic_power (fun k => Nat.cast_nonneg (N k))
    (hpos.trans_le hle) rotation_limit
  have hn : ∀ k, 0 ≤ normalized (fun n => (Mone n : ℝ)) k :=
    fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨eₒ, heₒ, hM⟩ := asymptotic_power hn hpos ordered_limit
  refine ⟨e, eₒ, he, heₒ, ?_⟩
  filter_upwards [hN, hM] with k h1 h2
  refine ⟨h1, ?_⟩
  have hf : ((k-1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k-1)).ne'
  rw [mul_comm]
  exact (div_eq_iff hf).mp h2

end Unity
