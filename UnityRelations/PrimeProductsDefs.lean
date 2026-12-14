module

public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace Unity.PrimeProducts

open scoped Classical

noncomputable section

/-- The primes in the allowed set up to a real threshold, including the endpoint. -/
def primeSet (P : Set ℕ) (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter (· ∈ P)

/-- The partial Euler product used for restricted orders. -/
def rho (P : Set ℕ) (x : ℝ) : ℝ :=
  ∏ p ∈ primeSet P x, (p : ℝ) / ((p : ℝ) - 1)

@[simp] theorem mem_primeSet {P : Set ℕ} {x : ℝ} {p : ℕ} :
    p ∈ primeSet P x ↔ p.Prime ∧ p ∈ P ∧ (p : ℝ) ≤ x := by
  rw [primeSet, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hle, hp⟩, hP⟩
    have hx : 0 ≤ x := by
      by_contra! hn
      rw [Nat.floor_of_nonpos hn.le] at hle
      exact hp.pos.not_ge hle
    exact ⟨hp, hP, (Nat.le_floor_iff hx).mp hle⟩
  · rintro ⟨hp, hP, hle⟩
    exact ⟨⟨Nat.le_floor hle, hp⟩, hP⟩

end

end Unity.PrimeProducts
