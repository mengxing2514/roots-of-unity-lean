module

public import UnityRelations.VariableResultsDefs
public import UnityRelations.PrimeProductsBasic
public import UnityRelations.HeightLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The upper bound in terms of the length

The cutoff in the Euler product is logarithmic. We keep the factorial
when estimating the product, so the change to the normalization in
Theorem 1.4 costs only an absolute factor per position.
-/

@[expose] public section
noncomputable section
namespace Unity.VariableResults

open Unity.Variable Unity.PrimeProducts Real Filter

variable {k : ℕ}

private theorem rho_length (hk : 2 ≤ k) (hl : 1 ≤ log (k : ℝ))
    (hll : 3 ≤ log (log (k : ℝ))) :
    rho Set.univ (log (2 * (k : ℝ))) ≤ 40 * exp 1 * log (log (k : ℝ)) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h₁ : 1 ≤ log (2 * k) :=
    hl.trans (Real.log_le_log hp (by linarith))
  have h₂ : log (2 * k) ≤ 2 * log k := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith only [hl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₃ : log (2 * log (2 * k)) ≤ 2 * log (log k) := by
    refine (Real.log_le_log (by linarith : 0 < 2 * log (2 * k))
      (by linarith : 2 * log (2 * k) ≤ 4 * log k)).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith : log (k : ℝ) ≠ 0)]
    linarith only [hll, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine (rho_upper Set.univ h₁).trans ?_
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 20 * exp 1)).trans_eq (by ring)

/-- The common estimate before changing either normalization. -/
theorem length_bound (h : Upper) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧
      0 ≤ log (log (k : ℝ)) ∧ log (log k) ≤ k ∧
      log (log k) ≤ log (log (3 * k)) ∧
      ((Rational Set.univ k).ncard : ℝ) ≤ (k.factorial : ℝ) * (D * log (log k)) ^ k := by
  obtain ⟨C, hc, hu⟩ := h
  have hpos : 1 ≤ 40 * exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine ⟨C * (40 * exp 1), one_le_mul_of_one_le_of_one_le hc hpos, ?_⟩
  have ht : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => log (log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop 1),
    h2.eventually (eventually_ge_atTop 3)] with k hk hl hll
  change 1 ≤ log (k : ℝ) at hl
  change 3 ≤ log (log (k : ℝ)) at hll
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl' : 0 < log (k : ℝ) := by linarith only [hl]
  refine ⟨hk, by linarith only [hll], ?_, ?_, (hu Set.univ k).trans ?_⟩
  · linarith only [Real.log_le_sub_one_of_pos hk', Real.log_le_sub_one_of_pos hl']
  · exact Real.log_le_log hl' (Real.log_le_log hk' (by linarith))
  · have hc' : 0 ≤ C := zero_le_one.trans hc
    have hr := rho_pos Set.univ (log (2 * k))
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc' hr.le) ?_ k)
      (Nat.cast_nonneg _)
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (rho_length hk hl hll) hc'

private theorem shift {D L : ℝ} (hk : 2 ≤ k) (hd : 1 ≤ D) (h₀ : 0 ≤ L)
    (hl : L ≤ k) :
    (k.factorial : ℝ) * (D * L) ^ k ≤
      ((k-1).factorial : ℝ) * (4 * D ^ 2 * L) ^ (k-1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hn : 1 ≤ n := by omega
  have hk' : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
  have hD : 0 ≤ D := zero_le_one.trans hd
  have hd' : D ≤ D ^ n := by simpa using pow_le_pow_right₀ hd hn
  have hcost : ((n + 1 : ℕ) : ℝ) * (D * L) ≤ (4 * D) ^ n := by
    refine (mul_le_mul hk' (mul_le_mul hd' (hl.trans hk') h₀ (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    rw [show (4 : ℝ) * D = 2 * (D * 2) by ring, mul_pow, mul_pow]
  rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  calc
    _ = ((n.factorial : ℝ) * (D * L) ^ n) * (((n + 1 : ℕ) : ℝ) * (D * L)) := by ring
    _ ≤ ((n.factorial : ℝ) * (D * L) ^ n) * (4 * D) ^ n :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, show D * L * (4 * D) = 4 * D ^ 2 * L by ring]

theorem height_length (h : Upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ H : ℕ,
      ((Bounded H k).ncard : ℝ) ≤ ((k-1).factorial : ℝ) *
        (C * log (log (3 * (k : ℝ)))) ^ (k-1) := by
  obtain ⟨D, hd, hu⟩ := length_bound h
  have hd' : 0 < D := zero_lt_one.trans_le hd
  refine ⟨4 * D ^ 2, by positivity, ?_⟩
  filter_upwards [hu] with k hk
  obtain ⟨hk, h₀, h₁, h₂, hb⟩ := hk
  intro H
  have hsub := Set.ncard_le_ncard (bounded_subset H k) (HeightLower.rational_finite Set.univ k)
  refine (Nat.cast_le.mpr hsub).trans (hb.trans ((shift hk hd h₀ h₁).trans ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h₂ (by positivity)) _) (by positivity)

end Unity.VariableResults
end
