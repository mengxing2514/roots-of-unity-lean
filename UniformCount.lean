import UniformCount.TrialError
import UniformCount.DenseBound

/-!
A uniform bound for nondegenerate vanishing sums with fixed complex coefficients.
The quantitative estimate uses an explicit dissociated subset in each finite group
of roots of unity. Positions are ordered and the last position is k - 1.
-/

open Finset
open scoped Classical
noncomputable section

namespace UniformCount

/-- From a positive proportion of dissociated roots to the actual prediction
error estimate for every finite experiment, with no restriction on coefficients. -/
theorem root_error_from_density (Q : ℕ)
    (hD : ∀ (m : ℕ) [NeZero m], ∃ D : Finset (rootsOfUnity m ℂ),
      m ≤ D.card * Q ∧ IndependentSums D (rootHom m)) (t : ℕ) :
    Trial.RootErrorBound t (Q : ℝ) := by
  intro n _hn a _ha m _hm _hne _hdiv J hsize _hupper j _ht _hj
  obtain ⟨D, hcard, hd⟩ := hD m
  have hp : 0 < D.card := by
    by_contra! h
    have he : D.card = 0 := Nat.eq_zero_of_le_zero h
    rw [he, zero_mul] at hcard
    exact (NeZero.ne m) (Nat.eq_zero_of_le_zero hcard)
  have hN : Fintype.card (Fin (2^J)) * Fintype.card (Fin (n+1)) ≤ D.card * Q := by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact hsize.trans hcard
  exact Trial.actual_error_bound (Fin.last n) (Trial.rootZ a m) (rootHom m) a
    (rootHom_ne_zero m) D hd hp (Fin (2^J)) (Trial.rootZ_valid a m) Q hN j

/-- An absolute numerical constant, uniform over the length and the complete
family of fixed complex coefficients. Positions are ordered and the last is one. -/
theorem fixed_complex_bound_explicit :
    ∀ (k : ℕ) (hk : 2 ≤ k) (a : Fin k → ℂ),
      (∀ i, a i ≠ 0) →
      let solutions : Set (Fin k → ℂ) := {z |
        (∀ i, ∃ m : ℕ, 0 < m ∧ z i ^ m = 1) ∧
        z ⟨k - 1, by omega⟩ = 1 ∧
        (∑ i, a i * z i) = 0 ∧
        ∀ I : Finset (Fin k), I.Nonempty → I ≠ univ → (∑ i ∈ I, a i * z i) ≠ 0}
      solutions.Finite ∧ solutions.ncard ≤ k.factorial * (2 ^ 1000000) ^ k := by
  have h : Trial.RootErrorBound 26 ((2 ^ 26 : ℕ) : ℝ) :=
    root_error_from_density (2^26) Dense.dense_root_groups 26
  exact Trial.uniform_of_root_error26 (by norm_num) h

/-- One positive integer constant works for all lengths k and all fixed
families of nonzero complex coefficients. The statement includes finiteness. -/
theorem fixed_complex_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ (k : ℕ) (hk : 2 ≤ k) (a : Fin k → ℂ),
      (∀ i, a i ≠ 0) →
      let solutions : Set (Fin k → ℂ) := {z |
        (∀ i, ∃ m : ℕ, 0 < m ∧ z i ^ m = 1) ∧
        z ⟨k - 1, by omega⟩ = 1 ∧
        (∑ i, a i * z i) = 0 ∧
        ∀ I : Finset (Fin k), I.Nonempty → I ≠ univ → (∑ i ∈ I, a i * z i) ≠ 0}
      solutions.Finite ∧ solutions.ncard ≤ k.factorial * C ^ k := by
  exact ⟨2 ^ 1000000, pow_pos (by decide : 0 < (2 : ℕ)) _, fixed_complex_bound_explicit⟩

end UniformCount
