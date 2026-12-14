module

public import UnityRelations.RoughTreeCount
public import UnityRelations.RoughGlue
import Mathlib.Tactic.Positivity

/-! # Counting connected sets with prescribed large primes -/

@[expose] public section
noncomputable section
namespace Unity.RoughTree
open Finset Unity.RoughSplit
open scoped Classical

variable {n D l : ℕ} {y : ℝ} {P : Finset ℕ} {F : Finset (Finset ℂ)}

private theorem subsets {S : Finset ℂ} (h : Valid P S) (hy : 2 < y)
    (hp : ∀ p ∈ P, y < p) (hs : S.card ≤ 2*n) :
    ∀ T : Finset ℂ, T ⊆ S → (1 - loss n y) * (T.card : ℝ) ≤ RoughConnected.rank T :=
  fun _ ht => RoughRank.thin hy (modulus_squarefree h.prime) (h.large_prime hp)
    (fun z hz => h.root z (ht hz)) ((card_le_card ht).trans hs)

theorem gluing (hy : 2 < y) (hd0 : 0 ≤ loss n y) : Gluing n y := by
  intro A B l F X Z hd hne hp hl hF
  rcases F.eq_empty_or_nonempty with rfl | ⟨S, hs⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hv, he, rfl, rfl⟩ := hF S hs
  have hx := (left_card_le A B S).trans (he.le.trans hl)
  have hz := (right_card_le A B S).trans (he.le.trans hl)
  have hx' := subsets (hv.left hd) hy (fun p h => hp p (mem_union_left _ h)) hx
  have hz' := subsets (hv.right hd) hy (fun p h => hp p (mem_union_right _ h)) hz
  rw [show 2 * (n : ℝ) = ((2*n : ℕ) : ℝ) by simp]
  refine RoughGlue.card_le (modulus_pos hv.prime_left) (modulus_pos hv.prime_right)
    (modulus_coprime hv.prime hd) hd0 hl hx hz hx' hz' ?_
  intro T ht
  obtain ⟨htv, heq, hxT, hzT⟩ := hF T ht
  exact ⟨htv.root_mul hd, htv.connected, htv.card_two hne, heq.le, hxT, hzT⟩

/-- Count a family of connected sets of the same size whose members all
use exactly the primes P. At a leaf there is only one possibility. -/
theorem card_bound (hy : 2 < y) (hd0 : 0 ≤ loss n y) (hd1 : loss n y < 1)
    (hdy : 1 ≤ loss n y * y) (hp : ∀ p ∈ P, y < p)
    (hP : P.Nonempty) (hD : P.card ≤ 2 ^ D) (hl : l ≤ 2*n)
    (hF : ∀ S ∈ F, Valid P S ∧ S.card = l) :
    (F.card : ℝ) ≤ (2 * (n : ℝ) + 1) ^
      (14 * ((D : ℝ) + 1) * loss n y * l / (1 - loss n y)^D) :=
  tree_bound (gluing hy hd0) hy hd0 hd1 hdy hp hP hD hl hF

end Unity.RoughTree
end
