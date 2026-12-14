module

public import UnityRelations.RoughModuliBasic
public import UnityRelations.VariableMann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Mann's bound keeps the allowed order primes in the finite cutoff.
The remaining two groups of primes contribute a bounded multiple of
the Euler product at log(2N), uniformly in the allowed set.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughModuli
open Finset Real Unity.RoughSplit Unity.PrimeProducts
open scoped Classical

variable {P : Set ℕ} {N : ℕ}

theorem root (hN : 1 ≤ N) {z : Fin N → ℂ} (hz : z ∈ Variable.Rational P N) :
    ∀ i, z i ^ ((a P N * b P N) * d P N) = 1 := by
  obtain ⟨hnorm, hr, c, _, hs, hmin⟩ := hz
  choose f hf hpow hP using hr
  let M := ∏ i, f i
  have hM : 0 < M := prod_pos fun i _ => hf i
  have hzM (i : Fin N) (_ : i ∈ univ) : z i ^ M = 1 := by
    obtain ⟨l, hl⟩ := (show f i ∣ M from dvd_prod_of_mem f (mem_univ i))
    rw [hl, pow_mul, hpow, one_pow]
  let j : Fin N := ⟨N - 1, by omega⟩
  have hj := hnorm j (show N - 1 + 1 = N by omega)
  obtain ⟨m, _, hm, hsq, hbound, he⟩ := Variable.mann_divisor (b := c) hM (mem_univ j)
    hj hzM hs (fun I _ hi hn => hmin I hi hn)
  have hsub : m.primeFactors ⊆ Q P N := by
    intro p hp
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, _, hi⟩ := (hpr.prime.dvd_finsetProd_iff f).mp (hpd.trans hm)
    have hl := hbound p hp
    rw [card_univ, Fintype.card_fin] at hl
    exact mem_primeSet.mpr ⟨hpr, hP i p hpr hi, by exact_mod_cast hl⟩
  have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hdiv
  obtain ⟨l, hl⟩ := (show m ∣ modulus (Q P N) from hdiv)
  intro i
  rw [abd_eq P hN, hl, pow_mul, he i (mem_univ i), one_pow]

theorem ratio_le (P : Set ℕ) (N : ℕ) :
    ((b P N * d P N : ℕ) : ℝ) / ((b P N * d P N).totient : ℝ) ≤ rho P (Y N) := by
  let U := B P N ∪ D P N
  have hu : U ⊆ primeSet P (Y N) := by
    intro p hp
    have hq : p ∈ Q P N ∧ p ∉ A P N := by
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨hr, ha⟩ := mem_sdiff.mp hp
        exact ⟨R_subset P N hr, ha⟩
      · obtain ⟨hq, hr⟩ := mem_sdiff.mp hp
        exact ⟨hq, fun ha => hr (A_subset P N ha)⟩
    obtain ⟨hpr, hP, _⟩ := mem_primeSet.mp hq.1
    exact mem_primeSet.mpr ⟨hpr, hP, le_of_not_gt fun h => hq.2 (mem_filter.mpr ⟨hq.1, h⟩)⟩
  have hp := primeSet_primes P (Y N)
  have he := euler_mono hp hu
  rw [euler_eq_totient (s := U) (fun p h => hp _ (hu h))] at he
  rw [b, d, ← modulus_union (disjoint_BD P N)]
  exact he

/-- An explicit uniform comparison, already valid for N at least two. -/
theorem ratio (P : Set ℕ) (hN : 2 ≤ N) :
    ((b P N * d P N : ℕ) : ℝ) / ((b P N * d P N).totient : ℝ) ≤
      (360 * Real.exp 1) * rho P (log (2 * N)) := by
  let x := log (2 * (N : ℝ))
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ x := log_four.trans
    (Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ 2 * N))
  have h2x : 1 < 2 * x := by linarith
  have hL : L N ≤ 2 * x := by
    have h₂ : log 2 ≤ x := Real.log_le_log (by norm_num) (by linarith)
    unfold L
    rw [show 4 * (N : ℝ) = 2 * (2 * N) by ring, Real.log_mul (by norm_num) (by linarith)]
    exact (add_le_add_left h₂ x).trans_eq (by ring)
  have hy : Y N ≤ (2 * x) ^ 8 :=
    pow_le_pow_left₀ (zero_le_one.trans (L_ge (by omega : 1 ≤ N))) hL 8
  have ht : x ≤ (2 * x) ^ 8 := by
    calc
      _ ≤ (2 * x) ^ 1 := by rw [pow_one]; linarith
      _ ≤ _ := pow_le_pow_right₀ h2x.le (by decide)
  have hlog : log (2 * (2 * x) ^ 8) / log (2 * x) ≤ 9 := by
    rw [div_le_iff₀ (Real.log_pos h2x), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * x)
    norm_num
    linarith
  apply (ratio_le P N).trans
  apply (rho_mono (Set.Subset.refl P) hy).trans
  apply (rho_interval P hx ht).trans
  apply mul_le_mul_of_nonneg_right _ (rho_pos P x).le
  exact (mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 40 * exp 1)).trans_eq
    (by ring)

end Unity.RoughModuli
