module

public import UnityRelations.VariableResultsLength
public import UnityRelations.RationalOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting ordered tuples with a variable rational witness

The lower bound counts a single squarefree common order. The criterion
for a factorial times an exponential is expressed using the series of
reciprocals of the allowed primes.
-/

@[expose] public section
noncomputable section
namespace Unity.VariableResults

open Unity.Variable Unity.PrimeProducts Unity.RationalOrders Real Filter

theorem rational_subset (P : Set ℕ) (k : ℕ) : Rational P k ⊆ Rational Set.univ k := by
  rintro z ⟨hn, hr, hb⟩
  exact ⟨hn, fun i => rootOn_univ.mpr (hr i).isRoot, hb⟩

theorem rational_bounds (h : Upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, Squarefree m ∧
      c * k * log (log k) ≤ m ∧ (m : ℝ) ≤ C * k * log (log k) ∧
      (c * k * log (log k)) ^ k ≤
        ((Single {p : ℕ | (p : ℝ) ≤ 2 * log k} k m).ncard : ℝ) ∧
      (Single {p : ℕ | (p : ℝ) ≤ 2 * log k} k m).ncard ≤
        (Rational {p : ℕ | (p : ℝ) ≤ 2 * log k} k).ncard ∧
      (Rational {p : ℕ | (p : ℝ) ≤ 2 * log k} k).ncard ≤ (Rational Set.univ k).ncard ∧
      ((Rational Set.univ k).ncard : ℝ) ≤ (C * k * log (log k)) ^ k := by
  obtain ⟨c, C, hc, hC, hl⟩ := single_lower
  obtain ⟨D, hd, hu⟩ := length_bound h
  refine ⟨c, max C D, hc, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hl, hu] with k hk hu
  obtain ⟨m, hm, hml, hmu, A, ha, hsize⟩ := hk
  obtain ⟨_, hlog, _, _, hbound⟩ := hu
  let P := {p : ℕ | (p : ℝ) ≤ 2 * log k}
  have hf := HeightLower.rational_finite P k
  have hs := Set.ncard_le_ncard ha (hf.subset (single_subset P k m))
  rw [Set.ncard_coe_finset] at hs
  refine ⟨m, hm, hml, hmu.trans ?_, hsize.trans (Nat.cast_le.mpr hs),
    Set.ncard_le_ncard (single_subset P k m) hf,
    Set.ncard_le_ncard (rational_subset P k) (HeightLower.rational_finite Set.univ k),
    hbound.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C D) (Nat.cast_nonneg k)) hlog
  · have hk : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have hd' := zero_le_one.trans hd
    calc
      _ ≤ (k : ℝ) ^ k * (D * log (log k)) ^ k := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (D * k * log (log k)) ^ k := by rw [← mul_pow]; ring_nf
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C D) (Nat.cast_nonneg k)) hlog) k

theorem rational_iff (h : Upper) (P : Set ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((Rational P k).ncard : ℝ) ≤ (k.factorial : ℝ) * C ^ k) ↔
      Summable (fun p : {p : ℕ // p.Prime ∧ p ∈ P} => (p.val : ℝ)⁻¹) := by
  constructor
  · rintro ⟨C, hc, hb⟩
    by_contra hn
    obtain ⟨k, _, A, ha, hl⟩ := divergent_lower hn hc
    have hcard := Set.ncard_le_ncard ha (HeightLower.rational_finite P k)
    rw [Set.ncard_coe_finset] at hcard
    exact hl.not_ge ((Nat.cast_le.mpr hcard).trans (hb k))
  · intro hP
    obtain ⟨C, hc, hb⟩ := h
    obtain ⟨D, hd, he⟩ := rho_bounded hP
    have hc' : 0 < C := zero_lt_one.trans_le hc
    refine ⟨C * D, mul_pos hc' hd, ?_⟩
    intro k
    refine (hb P k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ k)
      (Nat.cast_nonneg _))
    · exact mul_nonneg hc'.le (rho_pos P _).le
    · exact mul_le_mul_of_nonneg_left (he _) hc'.le

end Unity.VariableResults
end
