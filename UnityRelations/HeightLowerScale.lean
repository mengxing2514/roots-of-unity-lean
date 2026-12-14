module

public import UnityRelations.PrimeProducts
public import UnityRelations.GrowthLimits

@[expose] public section

/-! A uniform conductor for the lower bound. Discarding the prime three
leaves that axis available for the common target construction. -/
noncomputable section
namespace Unity.HeightLower

open Unity.PrimeProducts Finset Real Filter
open scoped Classical

variable {k H : ℕ}

/-- The factor in the height estimate, before the absolute constant. -/
def factor (k H : ℕ) : ℝ :=
  min (log (2 * (H : ℝ))) (log (log (3 * (k : ℝ))))

theorem factor_nonneg (hk : 0 < k) (hlog : 16384 ≤ log (k : ℝ)) (hh : 1 ≤ H) :
    0 ≤ factor k H := by
  have hh' : (1 : ℝ) ≤ H := by exact_mod_cast hh
  have hmono := log_le_log (by positivity : (0 : ℝ) < k)
    (show (k : ℝ) ≤ 3*k by linarith)
  exact le_min (log_nonneg (by linarith)) (log_nonneg (by linarith))

theorem factor_small (k : ℕ) (hh : 1 ≤ H) (h : H ≤ 2) : factor k H ≤ 4 := by
  refine (min_le_left _ _).trans ?_
  have hh' : (H : ℝ) ≤ 2 := by exact_mod_cast h
  have hx : (0 : ℝ) < H := Nat.cast_pos.mpr hh
  linarith [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * H)]

private theorem cutoff (hk : 0 < k) (hlog : 16384 ≤ log (k : ℝ)) (hH : 3 ≤ H) :
    ∃ y : ℕ, 2 ≤ y ∧ y + 1 ≤ H ∧ (y : ℝ) ≤ log k / 64 ∧
      factor k H ≤ 4 * log y := by
  let b := ⌊log (k : ℝ) / 64⌋₊
  have hbl : 128 ≤ b := Nat.le_floor (by norm_num; linarith)
  have hbu : (b : ℝ) ≤ log k / 64 := Nat.floor_le (by linarith)
  let y := min (H-1) b
  have hy : 2 ≤ y := le_min (by omega) (by omega)
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hlogy : 0 ≤ log (y : ℝ) := log_nonneg (by linarith)
  have hpos : (0 : ℝ) < y := by linarith
  refine ⟨y, hy, by dsimp [y]; omega, le_trans
    (Nat.cast_le.mpr (min_le_right _ _)) hbu, ?_⟩
  rcases min_choice (H-1) b with he | he
  · have hH' : (H : ℝ) = y + 1 := by exact_mod_cast (show H = y + 1 by dsimp [y]; omega)
    have hpow : 2 * (H : ℝ) ≤ (y : ℝ)^3 := by
      have he' : (4 : ℝ) ≤ (y : ℝ)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right he' hpos.le]
    have h := log_le_log (by linarith : 0 < 2 * (H : ℝ)) hpow
    rw [log_pow] at h
    norm_num at h
    exact (min_le_left _ _).trans (by linarith)
  · have he' : y = b := he
    have hyb : (128 : ℝ) ≤ y := by rw [he']; exact_mod_cast hbl
    have hfloor : log (k : ℝ) / 64 < (y : ℝ) + 1 := he'.symm ▸ Nat.lt_floor_add_one _
    have hlog3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    have hu : log (3 * (k : ℝ)) ≤ (y : ℝ)^2 := by
      rw [log_mul (by norm_num) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hyb hpos.le]
    have hlo : 0 < log (3 * (k : ℝ)) :=
      lt_of_lt_of_le (by linarith : 0 < log (k : ℝ))
        (log_le_log (by positivity) (by linarith))
    have h := log_le_log hlo hu
    rw [log_pow] at h
    norm_num at h
    exact (min_le_right _ _).trans (by linarith)

/-- The cube budget absorbs the entire threshold, excess length and
rounding loss needed for amplification. -/
theorem choose_order (hk : 0 < k) (hlog : 16384 ≤ log (k : ℝ)) (hH : 3 ≤ H) :
    ∃ m y : ℕ, 0 < m ∧ Squarefree m ∧ ¬ 3 ∣ m ∧ 2 ≤ y ∧ y + 1 ≤ H ∧
      (∀ p ∈ m.primeFactors, p ≤ y) ∧ 300 * m^3 ≤ k-1 ∧
      factor k H ≤ 16 * ((m : ℝ) / m.totient) := by
  obtain ⟨y, hy, hH', hyk, hf⟩ := cutoff hk hlog hH
  let s := y.primesLE.erase 3
  let m := ∏ p ∈ s, p
  have hs (p) (hp : p ∈ s) : Nat.Prime p := (Nat.mem_primesLE.mp (mem_erase.mp hp).2).2
  have hm : 0 < m := prime_prod_pos hs
  have he : m.primeFactors = s := Nat.primeFactors_prod hs
  have h3 : ¬ 3 ∣ m := by
    intro h3
    have h := Nat.mem_primeFactors.mpr ⟨by decide, h3, hm.ne'⟩
    rw [he] at h
    exact notMem_erase _ _ h
  have hbounds : log (y : ℝ) / 4 ≤ (m : ℝ) / m.totient ∧
      log (m : ℝ) ≤ log 4 * y := erased_prime_bounds hy 3
  refine ⟨m,y,hm,prime_prod_squarefree hs,h3,hy,hH',?_,?_, by linarith [hbounds.1]⟩
  · intro p hp
    rw [he] at hp
    exact (Nat.mem_primesLE.mp (mem_erase.mp hp).2).1
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have h4 : log 4 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    have h300 : log 300 ≤ 300 := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<300)]
    have hlarge : log (300 * (m : ℝ)^3) < log (k : ℝ) := by
      rw [log_mul (by norm_num) (by positivity), log_pow]
      norm_num
      linarith [hbounds.2, mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) y)]
    have hlt : 300 * m^3 < k := by
      exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp hlarge
    omega

end Unity.HeightLower
end
