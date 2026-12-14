module

public import UnityRelations.RoughTreeBase
public import UnityRelations.RoughSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Bound the number of primes from the leaf sizes -/

@[expose] public section
noncomputable section
namespace Unity.RoughTree
open Finset Unity.RoughSplit
open scoped Classical

variable {n D : ℕ} {y : ℝ} {P : Finset ℕ} {S : Finset ℂ}

private theorem prime_leaf (hy : 2 < y) (hd0 : 0 ≤ loss n y) (hd1 : loss n y < 1)
    (hp : ∀ p ∈ P, y < p) (hc : P.card = 1) (hS : Valid P S) :
    (1 - loss n y)^D * P.card * y ≤ S.card := by
  obtain ⟨p, rfl⟩ := card_eq_one.mp hc
  have hle : (1 - loss n y)^D ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  rw [hc, Nat.cast_one, mul_one, hS.leaf_card]
  exact (mul_le_of_le_one_left (show 0 ≤ y by linarith) hle).trans
    (hp p (mem_singleton_self _)).le

/-- Every leaf is a full set of prime order roots. At each level we lose
at most one factor of 1 - δ in comparing their total size to the parent. -/
theorem prime_bound (hy : 2 < y) (hd0 : 0 ≤ loss n y) (hd1 : loss n y < 1)
    (hp : ∀ p ∈ P, y < p) (hP : P.Nonempty) (hD : P.card ≤ 2 ^ D)
    (hs : S.card ≤ 2*n) (hS : Valid P S) :
    (1 - loss n y)^D * P.card * y ≤ S.card := by
  induction D generalizing P S with
  | zero =>
    have hpos := card_pos.mpr hP
    rw [pow_zero] at hD
    exact prime_leaf hy hd0 hd1 hp (by omega) hS
  | succ D ih =>
    by_cases hc : P.card = 1
    · exact prime_leaf hy hd0 hd1 hp hc hS
    have hpos := card_pos.mpr hP
    obtain ⟨A, B, rfl, hd, ha, hb, hda, hdb⟩ := halves (by omega) hD
    have hleft := ih (fun p h => hp p (mem_union_left _ h)) ha hda
      ((left_card_le A B S).trans hs) (hS.left hd)
    have hright := ih (fun p h => hp p (mem_union_right _ h)) hb hdb
      ((right_card_le A B S).trans hs) (hS.right hd)
    have hn := sub_nonneg.mpr hd1.le
    rw [card_union_of_disjoint hd, Nat.cast_add, pow_succ]
    refine le_trans ?_ (hS.split_bound hd hP hy hp hs)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hleft hright) hn)
    exact le_of_eq (by unfold loss; ring)

/-- The child lengths cost two additional digits. The bound on the number
of leaves pays for them even when the parent size is small. -/
theorem cost_split {δ : ℝ} {D l i j : ℕ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (ha : (1 - δ)^(D+1) ≤ δ * l) (hs : (1 - δ) * ((i : ℝ) + j) ≤ l) :
    2 + (cost δ D i + cost δ D j + 12 * δ * l) ≤ cost δ (D+1) l := by
  have hpos : 0 < 1 - δ := sub_pos.mpr h1
  have hpow := pow_pos hpos (D+1)
  have hle : (1 - δ)^(D+1) ≤ 1 := pow_le_one₀ hpos.le (by linarith)
  have hδ : 0 ≤ δ * l := by positivity
  have hleft :
      cost δ D i + cost δ D j ≤ 14 * ((D : ℝ)+1) * δ * l / (1-δ)^(D+1) := by
    calc
      _ = 14 * ((D : ℝ)+1) * δ * ((1-δ) * ((i : ℝ)+j)) / (1-δ)^(D+1) := by
        unfold cost
        rw [pow_succ]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hpow.le
  have hright : 2 + 12 * δ * l ≤ 14 * δ * l / (1-δ)^(D+1) := by
    rw [le_div_iff₀ hpow]
    nlinarith only [ha, mul_le_mul_of_nonneg_left hle hδ]
  unfold cost at *
  rw [Nat.cast_succ]
  rw [show 14 * ((D : ℝ) + 1 + 1) * δ * l =
    14 * ((D : ℝ) + 1) * δ * l + 14 * δ * l by ring, add_div]
  linarith only [hleft, hright]

end Unity.RoughTree
end
