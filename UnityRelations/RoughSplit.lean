module

public import UnityRelations.RoughSplitLeaf
public import UnityRelations.RoughRank

/-!
# The size of the projected sets

The same loss parameter is used throughout the splitting tree. It
depends only on the original length bound and the lower prime cutoff.
-/

@[expose] public section
noncomputable section
namespace Unity.RoughSplit
open Finset Unity.RoughConnected
open scoped Classical

variable {P Q : Finset ℕ} {S : Finset ℂ} {n : ℕ} {y : ℝ}

theorem modulus_primes (hp : ∀ p ∈ P, p.Prime) : (modulus P).primeFactors = P :=
  Nat.primeFactors_prod hp

theorem Valid.large_prime (h : Valid P S) (hp : ∀ p ∈ P, y < p) :
    ∀ p : ℕ, p.Prime → p ∣ modulus P → y < p := by
  intro p hpr hdiv
  have hmem := (Nat.mem_primeFactors_of_ne_zero (modulus_pos h.prime).ne').mpr ⟨hpr,hdiv⟩
  rw [modulus_primes h.prime] at hmem
  exact hp p hmem

theorem Valid.thin (h : Valid P S) (hy : 2 < y) (hp : ∀ p ∈ P, y < p)
    (hs : S.card ≤ 2*n) :
    (1 - Real.log (4*(n : ℝ)) / ((y-1)*Real.log (y-1))) * S.card ≤ (rank S : ℝ) :=
  RoughRank.thin hy (modulus_squarefree h.prime) (h.large_prime hp) h.root hs

/-- The two projected sizes pay for the parent up to the common
near-independence loss. At least one prime must be present. -/
theorem Valid.split_bound (h : Valid (P ∪ Q) S) (hd : Disjoint P Q)
    (hne : (P ∪ Q).Nonempty) (hy : 2 < y) (hp : ∀ p ∈ P ∪ Q, y < p)
    (hs : S.card ≤ 2*n) :
    (1 - Real.log (4*(n : ℝ)) / ((y-1)*Real.log (y-1))) *
      (((RoughSplit.left P Q S).card : ℝ) + (RoughSplit.right P Q S).card) ≤ S.card := by
  have hl := (h.left hd).thin hy (fun p hP => hp p (mem_union_left _ hP))
    ((left_card_le P Q S).trans hs)
  have hr := (h.right hd).thin hy (fun p hQ => hp p (mem_union_right _ hQ))
    ((right_card_le P Q S).trans hs)
  rw [mul_add]
  exact (add_le_add hl hr).trans (by exact_mod_cast h.rank_sum hd hne)

end Unity.RoughSplit
end
