module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite Euler product estimate

Expanding the product of 1 + 1/p over squarefree divisors and bounding its
logarithmic moment leaves at least half the mass below (2N)^8. A harmonic
sum bounds this part. We use Chebyshev's estimate for the sum of log p.
-/

namespace Unity.MergedAxes

open Finset Real

noncomputable section

theorem half_le_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem half_le_log_twice {N : ℕ} (hn : 1 ≤ N) : (1 : ℝ) / 2 ≤ log (2 * N) := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  exact half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))

theorem prime_log_head (N : ℕ) :
    (∑ p ∈ N.primesLE, log (p : ℝ)) ≤ log 4 * N := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)

private theorem prime_log_weight (N : ℕ) (hn : 1 ≤ N) :
    (∑ p ∈ N.primesLE, log (p : ℝ) / p) ≤ 4 * log N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N = 1
    · subst N
      simp
    have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hhalf : 1 ≤ N / 2 := by omega
    have ih' := ih (N / 2) (by omega) hhalf
    have hfilter : {p ∈ N.primesLE | p ≤ N / 2} = (N / 2).primesLE := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩
    have htail : (∑ p ∈ N.primesLE, log (p : ℝ) / p) ≤
        (∑ p ∈ (N / 2).primesLE, log (p : ℝ) / p) +
          2 / N * (∑ p ∈ N.primesLE, log (p : ℝ)) := by
      rw [← hfilter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hpr.pos
      have hlog := Real.log_nonneg hp'
      split
      · exact le_add_of_nonneg_right (mul_nonneg (by positivity) hlog)
      · next h =>
        rw [zero_add]
        have hrec : (1 : ℝ) / p ≤ 2 / N := by
          apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < p) hn').2
          rw [one_mul]
          exact_mod_cast (show N ≤ 2 * p by omega)
        exact (show log (p : ℝ) / p = (1 : ℝ) / p * log p by ring).le.trans
          (mul_le_mul_of_nonneg_right hrec hlog)
    have htheta : (2 : ℝ) / N * (∑ p ∈ N.primesLE, log (p : ℝ)) ≤ 4 * log 2 := by
      refine (mul_le_mul_of_nonneg_left (prime_log_head N)
        (show 0 ≤ (2 : ℝ) / N by positivity)).trans ?_
      have h4 : log 4 = 2 * log 2 := by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using
          (Real.log_pow (2 : ℝ) 2)
      rw [h4]
      exact le_of_eq (by field_simp; ring)
    have hh : (0 : ℝ) < (↑(N / 2) : ℝ) := by exact_mod_cast hhalf
    have hle : 2 * (↑(N / 2) : ℝ) ≤ N := by
      exact_mod_cast (show 2 * (N / 2) ≤ N by omega)
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) hh.ne'] at hlog
    linarith only [htail, ih', htheta, hlog]

private theorem harmonic_bound (N : ℕ) (hn : 1 ≤ N) :
    (∑ k ∈ Icc 1 N, (k : ℝ)⁻¹) ≤ 1 + log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / (k + 1) by positivity)
    rw [Real.log_div hk'.ne' (by positivity)] at h
    have hid : (k : ℝ) / (k + 1) - 1 = -(k + 1 : ℝ)⁻¹ := by
      field_simp
      ring
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    linarith only [h, hid, ih (by omega)]

private def idx (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private theorem idx_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < idx s := Finset.prod_pos fun p hp => (hs p hp).pos

private def squareMass (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s.powerset, (idx t : ℝ)⁻¹

private def squareCost (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s.powerset, log (idx t : ℝ) * (idx t : ℝ)⁻¹

private theorem squareMass_prod (s : Finset ℕ) :
    squareMass s = ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
  rw [Finset.prod_one_add]
  simp only [squareMass, idx, Nat.cast_prod, Finset.prod_inv_distrib]

private theorem squareMass_pos (s : Finset ℕ) : 0 < squareMass s := by
  rw [squareMass_prod]
  exact Finset.prod_pos fun p _ => by positivity

private theorem squareCost_insert {p : ℕ} {s : Finset ℕ} (hps : p ∉ s)
    (hp : Nat.Prime p) (hs : ∀ q ∈ s, Nat.Prime q) :
    squareCost (insert p s) = (1 + (p : ℝ)⁻¹) * squareCost s +
      (log (p : ℝ) / p) * squareMass s := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold squareCost squareMass
  rw [Finset.sum_powerset_insert hps, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hsub := Finset.mem_powerset.mp ht
  have hpt : p ∉ t := fun h => hps (hsub h)
  have hi : idx (insert p t) = p * idx t := Finset.prod_insert hpt
  have hpos : (0 : ℝ) < idx t := by
    exact_mod_cast idx_pos (fun q hq => hs q (hsub hq))
  rw [hi, Nat.cast_mul, Real.log_mul hp'.ne' hpos.ne', mul_inv]
  ring

private theorem squareCost_bound {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    squareCost s ≤ (∑ p ∈ s, log (p : ℝ) / p) * squareMass s := by
  induction s using Finset.induction_on with
  | empty => simp [squareCost, idx]
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hm : squareMass (insert p s) = (1 + (p : ℝ)⁻¹) * squareMass s := by
      rw [squareMass_prod, squareMass_prod, Finset.prod_insert hps]
    have hM : squareMass s ≤ (1 + (p : ℝ)⁻¹) * squareMass s :=
      le_mul_of_one_le_left (squareMass_pos s).le (le_add_of_nonneg_right (by positivity))
    have hl : 0 ≤ log (p : ℝ) / p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hp.pos)) (Nat.cast_nonneg _)
    rw [squareCost_insert hps hp hs', Finset.sum_insert hps, hm]
    have hu := mul_le_mul_of_nonneg_left (ih hs')
      (show 0 ≤ 1 + (p : ℝ)⁻¹ by positivity)
    linarith only [hu, mul_le_mul_of_nonneg_left hM hl]

private theorem truncated_mass {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {R : ℕ} (hR : 1 ≤ R) :
    (∑ t ∈ s.powerset with idx t ≤ R, (idx t : ℝ)⁻¹) ≤ 1 + log R := by
  let T := s.powerset.filter fun t => idx t ≤ R
  have hpr {t : Finset ℕ} (ht : t ∈ T) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => hs p ((Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1) hp)
  have hinj : Set.InjOn idx (↑T : Set (Finset ℕ)) := by
    intro u hu v hv heq
    exact (Nat.primeFactors_prod (hpr hu)).symm.trans
      ((congrArg Nat.primeFactors heq).trans (Nat.primeFactors_prod (hpr hv)))
  have hsub : T.image idx ⊆ Icc 1 R := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨idx_pos (hpr ht), (Finset.mem_filter.mp ht).2⟩
  exact (Finset.sum_le_sum_of_injOn idx hinj hsub (fun _ _ => le_rfl)
    (fun _ _ _ => by positivity)).trans (harmonic_bound R hR)

private theorem truncate_cost {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {R : ℕ} (hR : 1 ≤ R) :
    log R * squareMass s ≤ log R * (1 + log R) + squareCost s := by
  have hlR := Real.log_nonneg (show (1 : ℝ) ≤ R by exact_mod_cast hR)
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (truncated_mass hs hR) hlR)
    (squareCost s))
  unfold squareMass squareCost
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  have hm : 1 ≤ idx t := idx_pos (fun p hp => hs p ((Finset.mem_powerset.mp ht) hp))
  have hm' : (1 : ℝ) ≤ idx t := by exact_mod_cast hm
  split
  · exact le_add_of_nonneg_right (mul_nonneg (Real.log_nonneg hm') (by positivity))
  · next h =>
    rw [mul_zero, zero_add]
    have hle : (R : ℝ) ≤ idx t := by exact_mod_cast (le_of_not_ge h)
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (show 0 < R from hR)) hle) (by positivity)

private theorem squareMass_bound (N : ℕ) (hn : 1 ≤ N) :
    squareMass N.primesLE ≤ 20 * log (2 * N) := by
  have hs : ∀ p ∈ N.primesLE, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hR : 1 ≤ (2 * N)^8 := Nat.one_le_pow _ _ (by omega)
  have hlog : log (((2 * N)^8 : ℕ) : ℝ) = 8 * log (2 * N) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have upper := truncate_cost hs hR
  rw [hlog] at upper
  have hl := half_le_log_twice hn
  have hl' : 0 < log (2 * N) := by linarith
  have cost : squareCost N.primesLE ≤ 4 * log (2 * N) * squareMass N.primesLE := by
    have hmono := Real.log_le_log hN (show (N : ℝ) ≤ 2 * N by linarith)
    refine (squareCost_bound hs).trans
      (mul_le_mul_of_nonneg_right ?_ (squareMass_pos _).le)
    linarith only [prime_log_weight N hn, hmono]
  have mid : squareMass N.primesLE ≤ 2 * (1 + 8 * log (2 * N)) := by
    apply le_of_mul_le_mul_left _ hl'
    linarith only [upper, cost]
  linarith only [hl, mid]

private def err (p : ℕ) := ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹

private theorem err_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ err p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  apply sub_nonneg.mpr
  simpa only [one_div] using (one_div_le_one_div_of_le (by linarith : 0 < (p : ℝ) - 1)
    (by linarith : (p : ℝ) - 1 ≤ p))

private theorem err_sum (N : ℕ) (hn : 1 ≤ N) :
    ∑ p ∈ Icc 2 N, err p = 1 - (N : ℝ)⁻¹ := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    simp only [err, Nat.cast_succ, add_sub_cancel_right]
    ring

private theorem log_ratio_le {p : ℕ} (hp : 2 ≤ p) :
    log ((p : ℝ) / (p - 1)) ≤ log (1 + (p : ℝ)⁻¹) + err p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have h₂ : 0 < (p : ℝ) := by linarith
  have h₃ : 0 < (p : ℝ) + 1 := by linarith
  have hid : (p : ℝ) / (p - 1) =
      (1 + (p : ℝ)⁻¹) * (1 + 1 / (((p : ℝ) - 1) * (p + 1))) := by
    field_simp
    ring
  rw [hid, Real.log_mul (by positivity) (by positivity)]
  apply add_le_add_right
  have hh := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 1 / (((p : ℝ) - 1) * (p + 1)) by positivity)
  have herr : err p = 1 / (((p : ℝ) - 1) * p) := by
    unfold err
    field_simp
    ring
  rw [herr]
  have hle := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
    (mul_pos h₁ h₂) (mul_le_mul_of_nonneg_left (by linarith : (p : ℝ) ≤ p + 1) h₁.le)
  linarith only [hh, hle]

/-- A uniform upper bound for the logarithm of the partial Euler product. -/
theorem mertens (N : ℕ) (hn : 1 ≤ N) :
    (∑ p ∈ N.primesLE, log ((p : ℝ) / (p - 1))) ≤
      1 + log (20 * log (2 * N)) := by
  have hsub : N.primesLE ⊆ Finset.Icc 2 N := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩
  have herr : (∑ p ∈ N.primesLE, err p) ≤ 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => err_nonneg (Finset.mem_Icc.mp hp).1)).trans ?_
    rw [err_sum N hn]
    exact sub_le_self _ (by positivity)
  have hmass := Real.log_le_log (squareMass_pos _) (squareMass_bound N hn)
  rw [squareMass_prod, Real.log_prod (fun _ _ => by positivity)] at hmass
  calc
    _ ≤ ∑ p ∈ N.primesLE, (log (1 + (p : ℝ)⁻¹) + err p) :=
      Finset.sum_le_sum fun _ hp => log_ratio_le (Nat.mem_primesLE.mp hp).2.two_le
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      linarith only [herr, hmass]

end

end Unity.MergedAxes
