module

public import UnityRelations.HeightLowerBound
public import UnityRelations.HeightEdges
public import UnityRelations.VariableMann

@[expose] public section

/-! The lower estimate in Theorem 1.4, with distinct roots and last
coefficient -1. The auxiliary finite sample is also available on its own. -/
noncomputable section
namespace Unity.HeightLower

open Unity.HeightEdges Unity.Variable Finset Real Filter
open scoped Classical

variable {k H : ℕ}

/-- One explicit constant and a uniform, deliberately generous threshold. -/
theorem lower_explicit (hk : 16384 ≤ log (k : ℝ)) (hH : 1 ≤ H) :
    ∃ A : Finset (Fin k → ℂ), (∀ z ∈ A, z ∈ Distinct H k) ∧
      ((k-1).factorial : ℝ) *
        (1 / (131072 * exp 1) * factor k H) ^ (k-1) ≤ (A.card : ℝ) := by
  have hk' : 0 < k := Nat.pos_of_ne_zero fun h => by norm_num [h] at hk
  have hnum : 2401 ≤ k := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    exact_mod_cast (show (2401 : ℝ) ≤ k by linarith)
  have h := lower_of_blocks (by norm_num : (0 : ℝ) < 1/8192)
    many_blocks_explicit hnum hk hH
  have he : min (1/8192 : ℝ) 1 / 16 / exp 1 = 1 / (131072 * exp 1) := by
    rw [min_eq_left (by norm_num : (1/8192 : ℝ) ≤ 1)]
    ring
  rwa [he] at h

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ H : ℕ, 1 ≤ H →
      ∃ A : Finset (Fin k → ℂ), (∀ z ∈ A, z ∈ Distinct H k) ∧
        ((k-1).factorial : ℝ) *
          (c * min (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ))))) ^ (k-1) ≤ (A.card : ℝ) := by
  refine ⟨1 / (131072 * exp 1), by positivity, ?_⟩
  have hlog : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 16384)] with k hk
  exact fun H hH => lower_explicit hk hH

/-- Mann's order constraint gives a finite ambient set for all witnesses,
irrespective of the coefficient heights. -/
theorem rational_finite (P : Set ℕ) (k : ℕ) : (Rational P k).Finite := by
  cases k with
  | zero => exact Set.toFinite _
  | succ n =>
    let m := ∏ p ∈ Nat.primesLE (n+1), p
    have hm : 0 < m := PrimeProducts.prime_prod_pos
      (fun p hp => (Nat.mem_primesLE.mp hp).2)
    let T : Finset (Fin (n+1) → ℂ) := Fintype.piFinset (fun _ => roots m)
    apply T.finite_toSet.subset
    rintro z ⟨hn,hr,b,hb,hs,hmin⟩
    have hu := mann (z := z) (b := b) (mem_univ (Fin.last n)) (hn _ rfl)
      (fun i _ => (hr i).isRoot) (fun i _ => hb i) hs (fun I _ => hmin I)
    apply Fintype.mem_piFinset.mpr
    intro i
    apply (mem_roots hm).mpr
    simpa only [m, card_univ, Fintype.card_fin] using hu i (mem_univ i)

theorem bounded_finite (H k : ℕ) : (Bounded H k).Finite :=
  (rational_finite Set.univ k).subset (bounded_subset H k)

theorem distinct_finite (H k : ℕ) : (Distinct H k).Finite :=
  (bounded_finite H k).subset (distinct_subset H k)

/-- Direct bound on the cardinalities in both formulations. -/
theorem lower_ncard (hk : 16384 ≤ log (k : ℝ)) (hH : 1 ≤ H) :
    ((k-1).factorial : ℝ) * (1 / (131072 * exp 1) * factor k H) ^ (k-1) ≤
      ((Distinct H k).ncard : ℝ) ∧
    (Distinct H k).ncard ≤ (Bounded H k).ncard := by
  obtain ⟨A,hA,hsize⟩ := lower_explicit hk hH
  have hsub : (A : Set (Fin k → ℂ)) ⊆ Distinct H k := fun _ h => hA _ h
  have hcard := Set.ncard_le_ncard hsub (distinct_finite H k)
  rw [Set.ncard_coe_finset] at hcard
  exact ⟨hsize.trans (Nat.cast_le.mpr hcard),
    Set.ncard_le_ncard (distinct_subset H k) (bounded_finite H k)⟩

theorem lower_bounded :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ H : ℕ, 1 ≤ H →
      ((k-1).factorial : ℝ) *
        (c * min (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ))))) ^ (k-1) ≤
        ((Bounded H k).ncard : ℝ) := by
  refine ⟨1 / (131072 * exp 1), by positivity, ?_⟩
  have hlog : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 16384)] with k hk
  intro H hH
  obtain ⟨hd,hb⟩ := lower_ncard hk hH
  exact hd.trans (Nat.cast_le.mpr hb)

/-- The displayed root formulation of the lower bound in Theorem 1.4.
The roots are required to be distinct and the last coefficient is fixed. -/
theorem lower_distinct :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ H : ℕ, 1 ≤ H →
      c * min (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ)))) ≤
        (((Distinct H k).ncard : ℝ) / (k-1).factorial) ^ (1 / ((k-1 : ℕ) : ℝ)) := by
  refine ⟨1 / (131072 * exp 1), by positivity, ?_⟩
  have hlog : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 16384)] with k hk hl
  intro H hH
  let b := 1 / (131072 * exp 1) * factor k H
  have hb : 0 ≤ b := mul_nonneg (by positivity) (factor_nonneg (by omega) hl hH)
  have hfac : 0 < ((k-1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : b ^ (k-1) ≤ ((Distinct H k).ncard : ℝ) / (k-1).factorial := by
    rw [le_div_iff₀ hfac, mul_comm]
    exact (lower_ncard hl hH).1
  have h := Real.rpow_le_rpow (pow_nonneg hb _) hs
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (k-1)))
  rw [Real.pow_rpow_inv_natCast hb (by omega : k - 1 ≠ 0)] at h
  simpa only [b, factor, one_div] using h

end Unity.HeightLower
end
