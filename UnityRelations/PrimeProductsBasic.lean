module

public import UnityRelations.PrimeProductsDefs
public import UnityRelations.MergedAxesMertens
public import Mathlib.Data.Nat.Totient

@[expose] public section

/-!
# Products over finite prime sets

The denominator of the density is the totient of the squarefree order.
The upper bound uses the elementary estimate already proved for merged axes.
-/

namespace Unity.PrimeProducts

open Finset Real
open scoped Classical

noncomputable section

variable {s t : Finset ℕ} {P Q : Set ℕ} {x y : ℝ}

def euler (s : Finset ℕ) : ℝ := ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1)

theorem factor_bounds {p : ℕ} (hp : p.Prime) :
    1 ≤ (p : ℝ) / (p - 1) ∧ (p : ℝ) / (p - 1) ≤ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd : (0 : ℝ) < p - 1 := by linarith
  exact ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_iff₀ hd).2 (by linarith)⟩

theorem one_le_euler (hs : ∀ p ∈ s, Nat.Prime p) : 1 ≤ euler s :=
  Finset.one_le_prod₀ fun p hp => (factor_bounds (hs p hp)).1

theorem euler_mono (ht : ∀ p ∈ t, Nat.Prime p) (hst : s ⊆ t) : euler s ≤ euler t := by
  have he : euler (t \ s) * euler s = euler t := Finset.prod_sdiff hst
  rw [← he]
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le_euler fun p hp => ht p (hst hp)))
    (one_le_euler fun p hp => ht p (Finset.mem_sdiff.mp hp).1)

theorem prime_prod_pos (hs : ∀ p ∈ s, Nat.Prime p) : 0 < ∏ p ∈ s, p :=
  Finset.prod_pos fun p hp => (hs p hp).pos

theorem prime_prod_squarefree (hs : ∀ p ∈ s, Nat.Prime p) : Squarefree (∏ p ∈ s, p) := by
  simpa only [Nat.primeFactors_prod hs] using Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)

theorem totient_prod (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  have he := Nat.totient_mul_prod_primeFactors (∏ p ∈ s, p)
  rw [Nat.primeFactors_prod hs, Nat.mul_comm (Nat.totient _)] at he
  exact Nat.eq_of_mul_eq_mul_left (prime_prod_pos hs) he

theorem euler_eq_totient (hs : ∀ p ∈ s, Nat.Prime p) :
    euler s = ((∏ p ∈ s, p : ℕ) : ℝ) / ((∏ p ∈ s, p).totient : ℝ) := by
  rw [euler, totient_prod hs, Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).pos, Nat.cast_one]

theorem prime_prod_log_le {N : ℕ} (hs : s ⊆ N.primesLE) :
    Real.log ((∏ p ∈ s, p : ℕ) : ℝ) ≤ Real.log 4 * N := by
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => (Nat.mem_primesLE.mp (hs h)).2
  rw [Nat.cast_prod, Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p h _ =>
    Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.pos))).trans
    (Unity.MergedAxes.prime_log_head N)

theorem primeSet_primes (P : Set ℕ) (x : ℝ) : ∀ p ∈ primeSet P x, Nat.Prime p :=
  fun _ hp => (mem_primeSet.mp hp).1

theorem primeSet_mono (hp : P ⊆ Q) (hx : x ≤ y) : primeSet P x ⊆ primeSet Q y := by
  intro p h
  obtain ⟨hpr, hP, hle⟩ := mem_primeSet.mp h
  exact mem_primeSet.mpr ⟨hpr, hp hP, hle.trans hx⟩

@[simp] theorem primeSet_univ (x : ℝ) : primeSet Set.univ x = Nat.primesLE ⌊x⌋₊ := by
  simp [primeSet]

theorem one_le_rho (P : Set ℕ) (x : ℝ) : 1 ≤ rho P x :=
  one_le_euler (primeSet_primes P x)

theorem rho_pos (P : Set ℕ) (x : ℝ) : 0 < rho P x :=
  lt_of_lt_of_le zero_lt_one (one_le_rho P x)

theorem rho_mono (hp : P ⊆ Q) (hx : x ≤ y) : rho P x ≤ rho Q y :=
  euler_mono (primeSet_primes Q y) (primeSet_mono hp hx)

theorem rho_eq_totient (P : Set ℕ) (x : ℝ) :
    rho P x = ((∏ p ∈ primeSet P x, p : ℕ) : ℝ) /
      ((∏ p ∈ primeSet P x, p).totient : ℝ) :=
  euler_eq_totient (primeSet_primes P x)

theorem log_euler (hs : ∀ p ∈ s, Nat.Prime p) :
    Real.log (euler s) = ∑ p ∈ s, Real.log ((p : ℝ) / (p - 1)) :=
  Real.log_prod fun p hp => (lt_of_lt_of_le zero_lt_one (factor_bounds (hs p hp)).1).ne'

theorem rho_upper (P : Set ℕ) (hx : 1 ≤ x) :
    rho P x ≤ 20 * Real.exp 1 * Real.log (2 * x) := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hpr : ∀ p ∈ Nat.primesLE ⌊x⌋₊, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hL := Unity.MergedAxes.half_le_log_twice hN
  have hpos : 0 < Real.log (2 * (⌊x⌋₊ : ℝ)) := by linarith
  have hlog := Unity.MergedAxes.mertens ⌊x⌋₊ hN
  rw [← log_euler hpr] at hlog
  have hbase : 0 < euler (Nat.primesLE ⌊x⌋₊) := lt_of_lt_of_le zero_lt_one (one_le_euler hpr)
  refine (euler_mono hpr (show primeSet P x ⊆ Nat.primesLE ⌊x⌋₊ from
    Finset.filter_subset _ _)).trans ?_
  calc
    _ ≤ Real.exp (1 + Real.log (20 * Real.log (2 * (⌊x⌋₊ : ℝ)))) :=
      (Real.log_le_iff_le_exp hbase).mp hlog
    _ = 20 * Real.exp 1 * Real.log (2 * (⌊x⌋₊ : ℝ)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
        (Nat.floor_le (by linarith)) (by norm_num))) (by positivity)

end

end Unity.PrimeProducts
