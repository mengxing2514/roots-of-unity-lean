module

public import UnityRelations.RationalUpper

/-!
# Theorem 1.5 of Counting relations and colouring the roots of unity

Only the ordered tuple is counted. In the first lower bound even the
least common multiple of its orders is prescribed, and the coordinates
are pairwise distinct. The upper estimate is uniform in the allowed
set of order primes, including at the finitely many small lengths.
-/

@[expose] public section
noncomputable section
namespace Unity
open Variable PrimeProducts Real Filter

theorem theorem_1_5 :
    (∀ (P : Set ℕ) (k : ℕ), (Rational P k).Finite) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, Squarefree m ∧
      c * k * log (log k) ≤ m ∧ (m : ℝ) ≤ C * k * log (log k) ∧
      (c * k * log (log k)) ^ k ≤
        ((Single {p : ℕ | (p : ℝ) ≤ 2 * log k} k m).ncard : ℝ) ∧
      (Single {p : ℕ | (p : ℝ) ≤ 2 * log k} k m).ncard ≤
        (Rational {p : ℕ | (p : ℝ) ≤ 2 * log k} k).ncard ∧
      (Rational {p : ℕ | (p : ℝ) ≤ 2 * log k} k).ncard ≤ (Rational Set.univ k).ncard ∧
      ((Rational Set.univ k).ncard : ℝ) ≤ (C * k * log (log k)) ^ k) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Set ℕ) (k : ℕ),
      ((Rational P k).ncard : ℝ) ≤ (k.factorial : ℝ) *
        (C * rho P (log (2 * (k : ℝ)))) ^ k) ∧
    ∀ P : Set ℕ, (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((Rational P k).ncard : ℝ) ≤ (k.factorial : ℝ) * C ^ k) ↔
        Summable (fun p : {p : ℕ // p.Prime ∧ p ∈ P} => (p.val : ℝ)⁻¹) :=
  ⟨HeightLower.rational_finite, VariableResults.rational_bounds RationalUpper.uniform,
    RationalUpper.uniform, VariableResults.rational_iff RationalUpper.uniform⟩

end Unity
