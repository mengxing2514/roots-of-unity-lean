module

public import UnityRelations.RoughSplitProjection
public import UnityRelations.PrimeProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The three disjoint prime sets used in the length cutoff. -/

@[expose] public section
noncomputable section

namespace Unity.RoughModuli
open Finset Real Unity.RoughSplit Unity.PrimeProducts
open scoped Classical

def L (N : ℕ) : ℝ := log (4 * N)
def y (N : ℕ) : ℝ := L N ^ 4
def Y (N : ℕ) : ℝ := L N ^ 8

variable (P : Set ℕ) (N : ℕ)

def Q : Finset ℕ := primeSet P N
def R : Finset ℕ := (Q P N).filter fun p => y N < (p : ℝ)
def A : Finset ℕ := (Q P N).filter fun p => Y N < (p : ℝ)
def B : Finset ℕ := R P N \ A P N
def D : Finset ℕ := Q P N \ R P N

def a : ℕ := modulus (A P N)
def b : ℕ := modulus (B P N)
def d : ℕ := modulus (D P N)

theorem log_four : 1 ≤ log 4 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [Real.log_inv] at h
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

theorem L_ge {N : ℕ} (hN : 1 ≤ N) : 1 ≤ L N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact log_four.trans (Real.log_le_log (by norm_num) (le_mul_of_one_le_right (by norm_num) h))

theorem y_le_Y (N : ℕ) : y N ≤ Y N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [y, Y, L]
  exact pow_le_pow_right₀ (L_ge hN) (by decide : 4 ≤ 8)

theorem Q_primes : ∀ p ∈ Q P N, p.Prime := primeSet_primes P N

theorem R_subset : R P N ⊆ Q P N := filter_subset _ _

theorem A_subset : A P N ⊆ R P N := by
  intro p hp
  obtain ⟨h, h'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h, lt_of_le_of_lt (y_le_Y N) h'⟩

theorem B_subset : B P N ⊆ R P N := sdiff_subset
theorem D_subset : D P N ⊆ Q P N := sdiff_subset

theorem R_primes : ∀ p ∈ R P N, p.Prime :=
  fun p hp => Q_primes P N p (R_subset P N hp)

theorem A_primes : ∀ p ∈ A P N, p.Prime :=
  fun p hp => R_primes P N p (A_subset P N hp)

theorem B_primes : ∀ p ∈ B P N, p.Prime :=
  fun p hp => R_primes P N p (B_subset P N hp)

theorem D_primes : ∀ p ∈ D P N, p.Prime :=
  fun p hp => Q_primes P N p (D_subset P N hp)

theorem A_large : ∀ p ∈ A P N, Y N < (p : ℝ) := fun _ h => (mem_filter.mp h).2
theorem R_large : ∀ p ∈ R P N, y N < (p : ℝ) := fun _ h => (mem_filter.mp h).2

theorem R_le : ∀ p ∈ R P N, p ≤ N := by
  intro p hp
  exact_mod_cast (mem_primeSet.mp (R_subset P N hp)).2.2

theorem a_pos : 0 < a P N := modulus_pos (A_primes P N)
theorem b_pos : 0 < b P N := modulus_pos (B_primes P N)
theorem d_pos : 0 < d P N := modulus_pos (D_primes P N)
theorem a_squarefree : Squarefree (a P N) := modulus_squarefree (A_primes P N)

theorem disjoint_AB : Disjoint (A P N) (B P N) := disjoint_sdiff
theorem disjoint_RD : Disjoint (R P N) (D P N) := disjoint_sdiff
theorem disjoint_AD : Disjoint (A P N) (D P N) :=
  disjoint_of_subset_left (A_subset P N) (disjoint_RD P N)
theorem disjoint_BD : Disjoint (B P N) (D P N) :=
  disjoint_of_subset_left (B_subset P N) (disjoint_RD P N)

private theorem coprime_sets {S T : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (ht : ∀ p ∈ T, p.Prime) (hd : Disjoint S T) : (modulus S).Coprime (modulus T) := by
  apply modulus_coprime _ hd
  intro p hp
  exact (mem_union.mp hp).elim (hs p) (ht p)

theorem coprime_ab : (a P N).Coprime (b P N) :=
  coprime_sets (A_primes P N) (B_primes P N) (disjoint_AB P N)

theorem coprime_ad : (a P N).Coprime (d P N) :=
  coprime_sets (A_primes P N) (D_primes P N) (disjoint_AD P N)

theorem coprime_bd : (b P N).Coprime (d P N) :=
  coprime_sets (B_primes P N) (D_primes P N) (disjoint_BD P N)

theorem coprime_ab_d : (a P N * b P N).Coprime (d P N) :=
  (coprime_ad P N).mul_left (coprime_bd P N)

theorem coprime_a_bd : (a P N).Coprime (b P N * d P N) :=
  (coprime_ab P N).mul_right (coprime_ad P N)

theorem ab_eq {N : ℕ} (_hN : 1 ≤ N) : a P N * b P N = modulus (R P N) := by
  rw [a, b, ← modulus_union (disjoint_AB P N), B, Finset.union_sdiff_of_subset (A_subset P N)]

theorem abd_eq {N : ℕ} (hN : 1 ≤ N) :
    a P N * b P N * d P N = modulus (Q P N) := by
  rw [ab_eq P hN, d, ← modulus_union (disjoint_RD P N), D,
    Finset.union_sdiff_of_subset (R_subset P N)]

theorem log_d : log (d P N : ℝ) ≤ log 4 * y N := by
  have hy : 0 ≤ y N := by unfold y; positivity
  have hs : D P N ⊆ Nat.primesLE ⌊y N⌋₊ := by
    intro p hp
    obtain ⟨hq, hr⟩ := mem_sdiff.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_of_not_gt (fun h => hr (mem_filter.mpr ⟨hq, h⟩))),
      Q_primes P N p hq⟩
  exact (prime_prod_log_le hs).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hy) (zero_le_one.trans log_four))

end Unity.RoughModuli
