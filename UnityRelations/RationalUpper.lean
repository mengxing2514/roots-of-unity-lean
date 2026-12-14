module

public import UnityRelations.RationalProjection
public import UnityRelations.VariableResults

/-!
# The uniform rational upper bound

The same constant works for every allowed set of primes. At the finitely
many smaller lengths use the universal family, which is finite by Mann's
bound. At length zero the ambient space itself has only one element.
-/

@[expose] public section
noncomputable section
namespace Unity.RationalUpper
open Unity.Variable Unity.PrimeProducts Unity.RoughModuli Unity.VariableResults
open Finset Real Filter
open scoped Classical

def factor (C : ℝ) : ℝ := exp 31 * 2 * exp 16 * 4 * C^2 * (360 * exp 1)

theorem factor_ge {C : ℝ} (hC : 1 ≤ C) : 1 ≤ factor C := by
  have h₁ := Real.one_le_exp (show (0:ℝ) ≤ 31 by norm_num)
  have h₂ := Real.one_le_exp (show (0:ℝ) ≤ 16 by norm_num)
  have h₃ := Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)
  have h₄ := one_le_pow₀ hC (n := 2)
  have h₅ := one_le_mul_of_one_le_of_one_le h₁ (by norm_num : (1:ℝ) ≤ 2)
  have h₆ := one_le_mul_of_one_le_of_one_le h₅ h₂
  have h₇ := one_le_mul_of_one_le_of_one_le h₆ (by norm_num : (1:ℝ) ≤ 4)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₇ h₄)
    (one_le_mul_of_one_le_of_one_le (by norm_num) h₃)

theorem combine {k : ℕ} {C ρ r : ℝ}
    (hC : 1 ≤ C) (hρ : 1 ≤ ρ) (hr : ρ ≤ 360 * exp 1 * r) :
    exp 31 ^ (k+1) * ((k.factorial : ℝ) *
      (2^(k+1) * (exp 16 ^ (k+1) * (4^(k+1) * (C^(2*k+1) * ρ^k))))) ≤
      ((k+1).factorial : ℝ) * (factor C * r) ^ (k+1) := by
  have hc₀ := zero_le_one.trans hC
  have hr₀ := zero_le_one.trans hρ
  have hfac : (k.factorial : ℝ) ≤ (k+1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hc : C^(2*k+1) ≤ (C^2)^(k+1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  have hx : ρ^k ≤ (360 * exp 1 * r)^(k+1) :=
    (pow_le_pow_right₀ hρ (Nat.le_succ k)).trans (pow_le_pow_left₀ hr₀ hr _)
  calc
    _ ≤ exp 31 ^ (k+1) * (((k+1).factorial : ℝ) *
        (2^(k+1) * (exp 16 ^ (k+1) * (4^(k+1) * ((C^2)^(k+1) *
          (360 * exp 1 * r)^(k+1)))))) := by
            have hr' := hr₀.trans hr
            gcongr
    _ = _ := by unfold factor; simp only [mul_pow]; ring

theorem eventual :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ P : Set ℕ,
      ((Rational P N).ncard : ℝ) ≤ (N.factorial : ℝ) *
        (C * rho P (log (2 * (N : ℝ)))) ^ N := by
  obtain ⟨C, hC, hb⟩ := RowSampling.bound
  refine ⟨factor C, factor_ge hC, ?_⟩
  have hlim : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (eventually_ge_atTop 16)] with N hn hl
  intro P
  have hL : 16 ≤ L N := hl.trans (Real.log_le_log (by positivity) (by nlinarith))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have hf := HeightLower.rational_finite P (k+1)
  have hd := Nat.mul_pos (b_pos P (k+1)) (d_pos P (k+1))
  have hρ := RowSampling.one_le_ratio _ hd
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact (RationalProjection.count hn hL (hb _ hd) hC hρ hf.toFinset
      (fun _ hx => hf.mem_toFinset.mp hx)).trans (combine hC hρ (ratio P hn))

theorem uniform : Upper := by
  obtain ⟨C, hC, hu⟩ := eventual
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let U := ∑ j ∈ range N, (Rational Set.univ j).ncard
  let D : ℝ := max C U
  have hD : 1 ≤ D := hC.trans (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro P k
  have hr := one_le_rho P (log (2 * (k : ℝ)))
  have hr₀ := zero_le_one.trans hr
  have hc₀ := zero_le_one.trans hC
  rcases le_or_gt N k with hk | hk
  · exact (hN k hk P).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hc₀ hr₀) (mul_le_mul_of_nonneg_right
        (le_max_left _ _) hr₀) k) (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos k with rfl | hk'
  · have hh : (Rational P 0).ncard ≤ 1 := (Set.ncard_le_one
      (HeightLower.rational_finite _ _)).mpr fun _ _ _ _ => Subsingleton.elim _ _
    simpa using (Nat.cast_le.mpr hh : ((Rational P 0).ncard : ℝ) ≤ (↑(1:ℕ) : ℝ))
  have hsub := Set.ncard_le_ncard (rational_subset P k) (HeightLower.rational_finite _ _)
  have hU : (Rational P k).ncard ≤ U := hsub.trans
    (single_le_sum (f := fun j => (Rational Set.univ j).ncard)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hk))
  have hf : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hx := one_le_mul_of_one_le_of_one_le hD hr
  calc
    _ ≤ (U : ℝ) := Nat.cast_le.mpr hU
    _ ≤ D := le_max_right _ _
    _ ≤ D * rho P (log (2 * (k : ℝ))) := le_mul_of_one_le_right (zero_le_one.trans hD) hr
    _ ≤ (D * rho P (log (2 * (k : ℝ)))) ^ k := by simpa using pow_le_pow_right₀ hx hk'
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hx) _) hf

end Unity.RationalUpper
