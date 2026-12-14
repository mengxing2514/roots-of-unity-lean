module

public import UnityRelations.RoughFamilyCount
public import UnityRelations.RoughTree

/-!
# Exponential bound for connected families at the original length

All sets in the family contain 1 and use only primes above the fourth
power cutoff. The estimate is uniform in the set of allowed primes.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughFamily
open Finset Real Filter Unity.RoughConnected
open scoped Classical

theorem of_budget {N D : ℕ} {y : ℝ} (h : Budget N D y)
    (Q : Finset ℕ) (hQ : Q ⊆ Nat.primesLE N) (hp : ∀ p ∈ Q, y < p)
    (F : Finset (Finset ℂ))
    (hF : ∀ S ∈ F, 1 ∈ S ∧ Connected S ∧ (∀ z ∈ S, z ^ (∏ p ∈ Q, p) = 1) ∧ S.card ≤ N) :
    (F.card : ℝ) ≤ exp 31 ^ N := by
  refine combine h.positive hQ ?_ F hF
  intro P hPQ hn l hl G hg
  have hD : P.card ≤ 2 ^ D := (prime_count (hPQ.trans hQ)).trans h.depth
  have hy : ∀ p ∈ P, y < p := fun p h' => hp p (hPQ h')
  exact (RoughTree.card_bound h.cutoff h.nonneg h.small h.lower hy hn hD
    (show l ≤ 2 * N by omega) hg).trans (h.bound l hl)

/-- A numerical version at any length satisfying the threshold. -/
theorem card_bound_explicit {N : ℕ} (hn : 1 ≤ N) (hl : 16 ≤ log (4 * (N : ℝ)))
    (Q : Finset ℕ) (hQ : Q ⊆ Nat.primesLE N)
    (hp : ∀ p ∈ Q, (log (4 * (N : ℝ))) ^ 4 < p)
    (F : Finset (Finset ℂ))
    (hF : ∀ S ∈ F, 1 ∈ S ∧ Connected S ∧ (∀ z ∈ S, z ^ (∏ p ∈ Q, p) = 1) ∧ S.card ≤ N) :
    (F.card : ℝ) ≤ exp 31 ^ N :=
  of_budget (parameters hn hl) Q hQ hp F hF

theorem card_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ, Q ⊆ Nat.primesLE N →
      (∀ p ∈ Q, (log (4 * (N : ℝ))) ^ 4 < p) → ∀ F : Finset (Finset ℂ),
      (∀ S ∈ F, 1 ∈ S ∧ Connected S ∧ (∀ z ∈ S, z ^ (∏ p ∈ Q, p) = 1) ∧ S.card ≤ N) →
      (F.card : ℝ) ≤ C ^ N := by
  refine ⟨exp 31, Real.one_le_exp (by norm_num), ?_⟩
  filter_upwards [eventual_budget] with N hN
  exact of_budget hN

end Unity.RoughFamily
end
