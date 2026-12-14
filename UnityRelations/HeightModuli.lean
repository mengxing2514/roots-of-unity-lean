module

public import UnityRelations.HeightModuliBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
All remaining middle axes together have a bounded Euler product.
The estimate holds for every divisor chosen during descent.
-/

@[expose] public section
noncomputable section

namespace Unity.HeightModuli
open Finset Real Unity.RoughSplit Unity.PrimeProducts
open scoped Classical

variable {P N M : ℕ}

theorem log_scale (hP : 2 ≤ P) :
    log (2 * (Y P : ℝ)) ≤ 20 * log (2 * (P : ℝ)) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  rw [Y, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hp.ne']
  norm_num
  linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

theorem rho_Y (hP : 2 ≤ P) :
    rho Set.univ (Y P) ≤ 400 * Real.exp 1 * log (2 * (P : ℝ)) := by
  have hY : (1 : ℝ) ≤ Y P := by exact_mod_cast (show 1 ≤ Y P from (by omega : 1 ≤ P).trans (le_Y P))
  apply (rho_upper Set.univ hY).trans
  exact (mul_le_mul_of_nonneg_left (log_scale hP)
    (by positivity : (0 : ℝ) ≤ 20 * exp 1)).trans_eq (by ring)

theorem ratio (hP : 2 ≤ P) (hM : M ∣ m P N) :
    ((M * d P N : ℕ) : ℝ) / ((M * d P N).totient : ℝ) ≤
      400 * Real.exp 1 * log (2 * (P : ℝ)) := by
  have hdiv : M * d P N ∣ m P N * d P N := mul_dvd_mul hM (dvd_refl _)
  have hsq := (md_squarefree P N).squarefree_of_dvd hdiv
  have hsub : (M * d P N).primeFactors ⊆ primeSet Set.univ (Y P) := by
    intro p hp
    have hp' := Nat.primeFactors_mono hdiv (md_squarefree P N).ne_zero hp
    rw [(coprime_md P N).primeFactors_mul] at hp'
    have hy : p ≤ Y P := (mem_union.mp hp').elim (fun h => (mid_range P N p h).2)
      (fun h => (low_range P N p h).trans (le_Y P))
    exact mem_primeSet.mpr ⟨Nat.prime_of_mem_primeFactors hp, trivial, by exact_mod_cast hy⟩
  have he := euler_mono (primeSet_primes Set.univ (Y P)) hsub
  rw [euler_eq_totient (s := (M * d P N).primeFactors) (fun _ h => Nat.prime_of_mem_primeFactors h),
    Nat.prod_primeFactors_of_squarefree hsq] at he
  exact he.trans (rho_Y hP)

private theorem inverse_le_log {p : ℕ} (hp : p.Prime) :
    (p : ℝ)⁻¹ ≤ log ((p : ℝ) / (p - 1)) := by
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0 : ℝ) < p := by linarith
  have h₁ : (0 : ℝ) < p - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos h₀ h₁))
  rw [Real.log_inv, inv_div] at h
  have he : ((p : ℝ) - 1) / p - 1 = -(p : ℝ)⁻¹ := by field_simp; ring
  linarith only [h, he]

theorem euler_mid (hP : 2 ≤ P) (N : ℕ) : euler (mid P N) ≤ 800 * Real.exp 1 := by
  let S := primeSet Set.univ (Y P) \ primeSet Set.univ P
  have hs : mid P N ⊆ S := by
    intro p hp
    have h := mid_range P N p (by rwa [m_factors])
    exact mem_sdiff.mpr ⟨mem_primeSet.mpr ⟨mid_primes P N p hp, trivial, by exact_mod_cast h.2⟩,
      fun he => (show (P : ℝ) < p by exact_mod_cast h.1).not_ge (mem_primeSet.mp he).2.2⟩
  have hy : (P : ℝ) ≤ Y P := by exact_mod_cast le_Y P
  have h₁ : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have h₂ : (0 : ℝ) < log (2 * P) := Real.log_pos (by linarith)
  have hq : log (2 * (Y P : ℝ)) / log (2 * (P : ℝ)) ≤ 20 :=
    (div_le_iff₀ h₂).mpr (log_scale hP)
  have he : euler S * rho Set.univ P = rho Set.univ (Y P) :=
    Finset.prod_sdiff (primeSet_mono (Set.Subset.refl _) hy)
  apply (euler_mono (s := mid P N) (t := S)
    (fun p hp => primeSet_primes _ _ p (mem_sdiff.mp hp).1) hs).trans
  apply le_of_mul_le_mul_right _ (rho_pos Set.univ P)
  rw [he]
  apply (rho_interval Set.univ h₁ hy).trans
  apply mul_le_mul_of_nonneg_right _ (rho_pos Set.univ P).le
  exact (mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 40 * exp 1)).trans_eq (by ring)

theorem sum_mid (hP : 2 ≤ P) (N : ℕ) :
    (∑ p ∈ mid P N, (p : ℝ)⁻¹) ≤ Real.log (800 * Real.exp 1) := by
  have h := Real.log_le_log (zero_lt_one.trans_le (one_le_euler (mid_primes P N))) (euler_mid hP N)
  rw [log_euler (mid_primes P N)] at h
  exact (sum_le_sum fun p hp => inverse_le_log (mid_primes P N p hp)).trans h

end Unity.HeightModuli
