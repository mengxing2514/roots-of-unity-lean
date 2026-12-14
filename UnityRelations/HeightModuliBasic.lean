module

public import UnityRelations.RoughSplitProjection
public import UnityRelations.VariableMann
public import UnityRelations.PrimeProducts

/-!
The squarefree order from Mann's theorem is split at P and P to the
twentieth power. Only primes at most the actual length are used.
-/

@[expose] public section
noncomputable section

namespace Unity.HeightModuli
open Finset Unity.RoughSplit Unity.PrimeProducts
open scoped Classical

def Y (P : ℕ) : ℕ := P ^ 20

theorem le_Y (P : ℕ) : P ≤ Y P := Nat.le_self_pow (by decide : (20 : ℕ) ≠ 0) P

variable (P N : ℕ)

def above : Finset ℕ := N.primesLE.filter fun p => P < p
def high : Finset ℕ := N.primesLE.filter fun p => Y P < p
def mid : Finset ℕ := above P N \ high P N
def low : Finset ℕ := N.primesLE \ above P N

def n : ℕ := modulus (high P N)
def m : ℕ := modulus (mid P N)
def d : ℕ := modulus (low P N)

theorem above_subset : above P N ⊆ N.primesLE := filter_subset _ _
theorem high_subset : high P N ⊆ above P N := by
  intro p hp
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h, (le_Y P).trans_lt h'⟩

theorem mid_subset : mid P N ⊆ above P N := sdiff_subset
theorem low_subset : low P N ⊆ N.primesLE := sdiff_subset

theorem above_primes : ∀ p ∈ above P N, p.Prime :=
  fun _ h => (Nat.mem_primesLE.mp (above_subset P N h)).2

theorem high_primes : ∀ p ∈ high P N, p.Prime :=
  fun _ h => above_primes P N _ (high_subset P N h)

theorem mid_primes : ∀ p ∈ mid P N, p.Prime :=
  fun _ h => above_primes P N _ (mid_subset P N h)

theorem low_primes : ∀ p ∈ low P N, p.Prime :=
  fun _ h => (Nat.mem_primesLE.mp (low_subset P N h)).2

theorem n_pos : 0 < n P N := modulus_pos (high_primes P N)
theorem m_pos : 0 < m P N := modulus_pos (mid_primes P N)
theorem d_pos : 0 < d P N := modulus_pos (low_primes P N)

theorem n_squarefree : Squarefree (n P N) := modulus_squarefree (high_primes P N)
theorem m_squarefree : Squarefree (m P N) := modulus_squarefree (mid_primes P N)
theorem d_squarefree : Squarefree (d P N) := modulus_squarefree (low_primes P N)

theorem disjoint_nm : Disjoint (high P N) (mid P N) := disjoint_sdiff
theorem disjoint_above : Disjoint (above P N) (low P N) := disjoint_sdiff
theorem disjoint_md : Disjoint (mid P N) (low P N) :=
  disjoint_of_subset_left (mid_subset P N) (disjoint_above P N)

theorem nm_eq : n P N * m P N = modulus (above P N) := by
  rw [n, m, ← modulus_union (disjoint_nm P N), mid, union_sdiff_of_subset (high_subset P N)]

theorem nmd_eq : n P N * m P N * d P N = modulus N.primesLE := by
  rw [nm_eq, d, ← modulus_union (disjoint_above P N), low, union_sdiff_of_subset (above_subset P N)]

theorem nmd_squarefree : Squarefree (n P N * m P N * d P N) := by
  rw [nmd_eq]
  exact modulus_squarefree fun _ h => (Nat.mem_primesLE.mp h).2

theorem nm_squarefree : Squarefree (n P N * m P N) :=
  (Nat.squarefree_mul_iff.mp (nmd_squarefree P N)).2.1

theorem md_squarefree : Squarefree (m P N * d P N) :=
  (Nat.squarefree_mul_iff.mp (show Squarefree (n P N * (m P N * d P N)) by
    rw [← mul_assoc]; exact nmd_squarefree P N)).2.2

theorem coprime_nm_d : (n P N * m P N).Coprime (d P N) :=
  Nat.coprime_of_squarefree_mul (nmd_squarefree P N)

theorem coprime_n_md : (n P N).Coprime (m P N * d P N) :=
  Nat.coprime_of_squarefree_mul (by rw [← mul_assoc]; exact nmd_squarefree P N)

theorem coprime_nm : (n P N).Coprime (m P N) := Nat.coprime_of_squarefree_mul (nm_squarefree P N)
theorem coprime_nd : (n P N).Coprime (d P N) := (Nat.coprime_mul_iff_left.mp (coprime_nm_d P N)).1
theorem coprime_md : (m P N).Coprime (d P N) := Nat.coprime_of_squarefree_mul (md_squarefree P N)

theorem n_factors : (n P N).primeFactors = high P N := Nat.primeFactors_prod (high_primes P N)
theorem m_factors : (m P N).primeFactors = mid P N := Nat.primeFactors_prod (mid_primes P N)
theorem d_factors : (d P N).primeFactors = low P N := Nat.primeFactors_prod (low_primes P N)

theorem high_range (p : ℕ) (hp : p ∈ (n P N).primeFactors) : Y P < p := by
  rw [n_factors] at hp
  exact (mem_filter.mp hp).2

theorem mid_range (p : ℕ) (hp : p ∈ (m P N).primeFactors) : P < p ∧ p ≤ Y P := by
  rw [m_factors] at hp
  obtain ⟨ha, hh⟩ := mem_sdiff.mp hp
  obtain ⟨hq, hr⟩ := mem_filter.mp ha
  exact ⟨hr, le_of_not_gt fun h => hh (mem_filter.mpr ⟨hq,h⟩)⟩

theorem low_range (p : ℕ) (hp : p ∈ (d P N).primeFactors) : p ≤ P := by
  rw [d_factors] at hp
  obtain ⟨hq, ha⟩ := mem_sdiff.mp hp
  exact le_of_not_gt fun h => ha (mem_filter.mpr ⟨hq,h⟩)

theorem nm_range (p : ℕ) (hp : p ∈ (n P N * m P N).primeFactors) : P < p := by
  rw [nm_eq, modulus, Nat.primeFactors_prod (above_primes P N)] at hp
  exact (mem_filter.mp hp).2

theorem log_d : Real.log (d P N : ℝ) ≤ Real.log 4 * P := by
  apply prime_prod_log_le (s := low P N)
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨low_range P N p (by rwa [d_factors]), low_primes P N p hp⟩

theorem root {H N : ℕ} (hN : 1 ≤ N) {z : Fin N → ℂ} (hz : z ∈ Variable.Bounded H N) :
    ∀ i, z i ^ ((n P N * m P N) * d P N) = 1 := by
  obtain ⟨hnorm, hr, c, hc, hs, hmin⟩ := Variable.bounded_subset H N hz
  let j : Fin N := ⟨N-1, by omega⟩
  have hj := hnorm j (show N-1+1=N by omega)
  have hh := Variable.mann (z := z) (b := c) (mem_univ j) hj
    (fun i _ => (hr i).isRoot) (fun i _ => hc i) hs (fun I _ => hmin I)
  rw [card_univ, Fintype.card_fin] at hh
  rw [nmd_eq]
  exact fun i => hh i (mem_univ i)

end Unity.HeightModuli
