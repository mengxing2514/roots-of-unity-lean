module

public import UnityRelations.HeightLowerPacking
public import UnityRelations.HeightLowerScale

@[expose] public section

/-! The excess length in the packing costs at most one absolute
exponential factor, independently of the height. -/
noncomputable section
namespace Unity.HeightLower

open Unity.HeightEdges Unity.Variable Real Filter
open scoped Classical

variable {k H m d N : ℕ} {x : ℝ}

theorem rounding_loss (hx : 0 ≤ x) (hu : x ≤ m) (hN : 300 * m ^ 3 ≤ N)
    {l : ℕ} (hl : d*l ≤ N) (hgap : N ≤ d*l + 32*m^2) :
    (x / exp 1) ^ N ≤ (x ^ d) ^ l := by
  have hgap' : N - d*l ≤ 32*m^2 := by omega
  have he : (N-d*l) * m ≤ N := by
    nlinarith [Nat.mul_le_mul_right m hgap']
  have he' : ((N-d*l : ℕ) : ℝ) * m ≤ (N : ℝ) := by exact_mod_cast he
  have hrem : x ^ (N-d*l) ≤ exp 1 ^ N := by
    calc
      _ ≤ exp (m : ℝ) ^ (N-d*l) := pow_le_pow_left₀ hx
        (hu.trans (by linarith [add_one_le_exp (m : ℝ)])) _
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_nat_mul, mul_one]
        exact exp_le_exp.mpr he'
  rw [div_pow, div_le_iff₀ (by positivity), ← pow_mul]
  calc
    _ = x ^ (d*l) * x ^ (N-d*l) := by rw [← pow_add, Nat.add_sub_of_le hl]
    _ ≤ _ := mul_le_mul_of_nonneg_left hrem (pow_nonneg hx _)

theorem from_blocks (hm : 0 < m) (hH : 1 ≤ H) (hd : 2 ≤ d) (hdu : d ≤ 2*m)
    (hN : 300 * m^3 ≤ N) (F : Finset (Finset ℂ)) (hF : ∀ S ∈ F, Block m H d S)
    (hx : 0 ≤ x) (hu : x ≤ m) (hsize : x ^ d ≤ (F.card : ℝ)) :
    ∃ A : Finset (Fin (N+1) → ℂ), (∀ z ∈ A, z ∈ Distinct H (N+1)) ∧
      (N.factorial : ℝ) * (x / exp 1) ^ N ≤ (A.card : ℝ) := by
  obtain ⟨l, hl, hgap, A, hA, hcard⟩ := amplify hm hH hd hdu hN F hF
  refine ⟨A, hA, ?_⟩
  rw [hcard, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left ((rounding_loss hx hu hN hl hgap).trans
    (pow_le_pow_left₀ (pow_nonneg hx _) hsize l)) (Nat.cast_nonneg _)

/-- Uniform in H, including heights one and two. The finite sample
formulation does not require a finiteness assumption for the whole set. -/
theorem lower_of_blocks {c : ℝ} (hc : 0 < c)
    (hblocks : ∀ m y : ℕ, 0 < m → Squarefree m → ¬ 3 ∣ m →
      2 ≤ y → (∀ p ∈ m.primeFactors, p ≤ y) →
      ∃ d : ℕ, 2 ≤ d ∧ d ≤ m + 1 ∧ ∃ F : Finset (Finset ℂ),
        (∀ S ∈ F, Block m (y+1) d S) ∧ (c * m / m.totient)^d ≤ (F.card : ℝ))
    (hk : 2401 ≤ k) (hlarge : 16384 ≤ log (k : ℝ)) (hH : 1 ≤ H) :
    ∃ A : Finset (Fin k → ℂ), (∀ z ∈ A, z ∈ Distinct H k) ∧
      ((k-1).factorial : ℝ) * (min c 1 / 16 / exp 1 * factor k H) ^ (k-1) ≤ (A.card : ℝ) := by
  let C := min c 1 / 16
  have hC : 0 < C := by unfold C; positivity
  have hf := factor_nonneg (by omega : 0 < k) hlarge hH
  let x := C * factor k H
  have hx : 0 ≤ x := mul_nonneg hC.le hf
  have hpack : ∃ m d : ℕ, 0 < m ∧ 2 ≤ d ∧ d ≤ 2*m ∧ 300 * m^3 ≤ k-1 ∧
      x ≤ m ∧ ∃ F : Finset (Finset ℂ), (∀ S ∈ F, Block m H d S) ∧ x^d ≤ (F.card : ℝ) := by
    by_cases h3 : 3 ≤ H
    · obtain ⟨m,y,hm,hsq,hnd,hy,hym,hpr,hN,hbound⟩ := choose_order (by omega : 0 < k) hlarge h3
      obtain ⟨d,hd,hd',F,hF,hsize⟩ := hblocks m y hm hsq hnd hy hpr
      have hφ : (1 : ℝ) ≤ m.totient := by exact_mod_cast (Nat.totient_pos.mpr hm)
      have hr : 0 ≤ (m : ℝ) / m.totient := by positivity
      have hxi : x ≤ min c 1 * ((m : ℝ) / m.totient) :=
        calc
          _ ≤ C * (16 * ((m : ℝ) / m.totient)) := mul_le_mul_of_nonneg_left hbound hC.le
          _ = _ := by unfold C; ring
      have hxm : x ≤ m := hxi.trans ((mul_le_of_le_one_left hr (min_le_right _ _)).trans
        (div_le_self (Nat.cast_nonneg m) hφ))
      have hxc : x ≤ c * m / m.totient := by
        rw [mul_div_assoc]
        exact hxi.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr)
      exact ⟨m, d, hm, hd, by omega, hN, hxm, F, fun S h => block_mono (hF S h) hym,
        (pow_le_pow_left₀ hx hxc d).trans hsize⟩
    · obtain ⟨T,hT⟩ := pair_block hH
      have hu : C ≤ 1/16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      have hsmall : x ≤ 1 := by
        have h := mul_le_mul hu (factor_small k hH (by omega)) hf (by norm_num)
        unfold x
        linarith
      refine ⟨2, 2, by decide, by decide, by decide, by omega, by norm_num; linarith, {T},
        ?_, ?_⟩
      · intro S h
        rwa [Finset.mem_singleton.mp h]
      · rw [Finset.card_singleton, Nat.cast_one]
        exact pow_le_one₀ hx hsmall
  obtain ⟨m,d,hm,hd,hd',hN,hxm,F,hF,hsize⟩ := hpack
  have h := from_blocks hm hH hd hd' hN F hF hx hxm hsize
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have he : C / exp 1 * factor k H = x / exp 1 := by unfold x; ring
  rw [← he] at h
  exact h

end Unity.HeightLower
end
