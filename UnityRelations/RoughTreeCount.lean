module

public import UnityRelations.RoughTreePrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # From a bound for one split to a bound for an entire tree -/

@[expose] public section
noncomputable section
namespace Unity.RoughTree
open Finset Unity.RoughSplit
open scoped Classical

variable {n l D : ℕ} {y : ℝ} {A B P : Finset ℕ} {F : Finset (Finset ℂ)}

/-- The number of possible parents of two prescribed projections. -/
def Gluing (n : ℕ) (y : ℝ) : Prop :=
  ∀ {A B : Finset ℕ} {l : ℕ} {F : Finset (Finset ℂ)} {X Z : Finset ℂ},
    Disjoint A B → (A ∪ B).Nonempty → (∀ p ∈ A ∪ B, y < p) → l ≤ 2*n →
      (∀ S ∈ F, Valid (A ∪ B) S ∧ S.card = l ∧ left A B S = X ∧ right A B S = Z) →
        (F.card : ℝ) ≤ (2 * (n : ℝ) + 1) ^ (12 * loss n y * l)

def Bound (n : ℕ) (y : ℝ) (D : ℕ) (P : Finset ℕ) : Prop :=
  ∀ {l : ℕ} {F : Finset (Finset ℂ)}, l ≤ 2*n → (∀ S ∈ F, Valid P S ∧ S.card = l) →
    (F.card : ℝ) ≤ (2 * (n : ℝ) + 1) ^ cost (loss n y) D l

private theorem leaf (hd0 : 0 ≤ loss n y) (hd1 : loss n y < 1)
    (hP : P.card = 1) : Bound n y D P := by
  obtain ⟨p, rfl⟩ := card_eq_one.mp hP
  intro l F _ hF
  have hu : F.card ≤ 1 := card_le_one.mpr fun S hs T ht =>
    (hF S hs).1.leaf_unique (hF T ht).1
  refine le_trans (show (F.card : ℝ) ≤ 1 by exact_mod_cast hu) ?_
  exact Real.one_le_rpow (by simp) (cost_nonneg hd0 hd1 _ _)

/-- For two fixed child sizes, choose their projections independently,
then count all ways of joining them. -/
private theorem fixed_pair {i j : ℕ}
    (hg : Gluing n y) (hd : Disjoint A B) (hne : (A ∪ B).Nonempty)
    (hp : ∀ p ∈ A ∪ B, y < p)
    (ha : Bound n y D A) (hb : Bound n y D B) (hl : l ≤ 2*n)
    (hi : i ≤ 2*n) (hj : j ≤ 2*n)
    (hF : ∀ S ∈ F, Valid (A ∪ B) S ∧ S.card = l ∧
      (left A B S).card = i ∧ (right A B S).card = j) :
    (F.card : ℝ) ≤ (2 * (n : ℝ) + 1) ^
      (cost (loss n y) D i + cost (loss n y) D j + 12 * loss n y * l) := by
  have hleft : ((F.image (left A B)).card : ℝ) ≤
      (2 * (n : ℝ) + 1) ^ cost (loss n y) D i := by
    apply ha hi
    intro T ht
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ht
    exact ⟨(hF S hs).1.left hd, (hF S hs).2.2.1⟩
  have hright : ((F.image (right A B)).card : ℝ) ≤
      (2 * (n : ℝ) + 1) ^ cost (loss n y) D j := by
    apply hb hj
    intro T ht
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ht
    exact ⟨(hF S hs).1.right hd, (hF S hs).2.2.2⟩
  have hpos : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [Real.rpow_add hpos, Real.rpow_add hpos]
  refine fibres F (fun S => (left A B S, right A B S)) (by positivity) ?_ ?_
  · refine le_trans ?_ (mul_le_mul hleft hright (by positivity) (by positivity))
    rw [← Nat.cast_mul, Nat.cast_le]
    exact pair_card F (left A B) (right A B) _ _ fun S hs =>
      ⟨mem_image_of_mem _ hs, mem_image_of_mem _ hs⟩
  · rintro ⟨X, Z⟩ _
    apply hg (X := X) (Z := Z) hd hne hp hl
    intro S hs
    obtain ⟨hs, he⟩ := mem_filter.mp hs
    exact ⟨(hF S hs).1, (hF S hs).2.1, Prod.mk.inj he⟩

private theorem sizes (hl : l ≤ 2*n)
    (hF : ∀ S ∈ F, Valid (A ∪ B) S ∧ S.card = l) :
    ((F.image fun S => ((left A B S).card, (right A B S).card)).card : ℝ) ≤
      (2 * (n : ℝ) + 1) ^ (2 : ℝ) := by
  have h := pair_card F (fun S => (left A B S).card) (fun S => (right A B S).card)
    (range (2*n+1)) (range (2*n+1)) (by
      intro S hs
      have hle := (hF S hs).2.le.trans hl
      exact ⟨mem_range.mpr (Nat.lt_succ_of_le ((left_card_le A B S).trans hle)),
        mem_range.mpr (Nat.lt_succ_of_le ((right_card_le A B S).trans hle))⟩)
  rw [card_range] at h
  rw [Real.rpow_two, sq]
  exact_mod_cast h

private theorem step (hg : Gluing n y) (hy : 2 < y) (hd0 : 0 ≤ loss n y)
    (hd1 : loss n y < 1) (hdy : 1 ≤ loss n y * y)
    (hd : Disjoint A B) (hne : (A ∪ B).Nonempty)
    (hp : ∀ p ∈ A ∪ B, y < p) (hD : (A ∪ B).card ≤ 2^(D+1))
    (ha : Bound n y D A) (hb : Bound n y D B) : Bound n y (D+1) (A ∪ B) := by
  intro l F hl hF
  have hpos : 0 < 2 * (n : ℝ) + 1 := by positivity
  have ht : 1 ≤ 2 * (n : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  rw [show cost (loss n y) (D+1) l = 2 + (cost (loss n y) (D+1) l - 2) by ring,
    Real.rpow_add hpos]
  refine fibres F (fun S => ((left A B S).card, (right A B S).card))
    (by positivity) (sizes hl hF) ?_
  rintro ⟨i, j⟩ hij
  obtain ⟨S, hS, he⟩ := mem_image.mp hij
  obtain ⟨hi, hj⟩ := Prod.mk.inj he
  obtain ⟨hv, heq⟩ := hF S hS
  have hle := heq.le.trans hl
  have hc := prime_bound hy hd0 hd1 hp hne hD hle hv
  rw [heq] at hc
  have h1 : 1 ≤ ((A ∪ B).card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hh : (1 - loss n y)^(D+1) ≤ loss n y * l := by
    have hn : 0 ≤ 1 - loss n y := sub_nonneg.mpr hd1.le
    calc
      _ ≤ (1 - loss n y)^(D+1) * ((A ∪ B).card : ℝ) * (loss n y * y) :=
        le_trans (le_mul_of_one_le_right (by positivity) h1)
          (le_mul_of_one_le_right (by positivity) hdy)
      _ = loss n y * ((1 - loss n y)^(D+1) * ((A ∪ B).card : ℝ) * y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hd0
  have hs : (1 - loss n y) * ((i : ℝ) + j) ≤ l := by
    rw [← hi, ← hj, ← heq]
    exact hv.split_bound hd hne hy hp hle
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le ht
    (le_sub_iff_add_le'.mpr (cost_split hd0 hd1 hh hs)))
  refine fixed_pair hg hd hne hp ha hb hl (hi ▸ (left_card_le A B S).trans hle)
    (hj ▸ (right_card_le A B S).trans hle) ?_
  intro T ht
  obtain ⟨ht, hpair⟩ := mem_filter.mp ht
  exact ⟨(hF T ht).1, (hF T ht).2, Prod.mk.inj hpair⟩

theorem tree_bound (hg : Gluing n y) (hy : 2 < y) (hd0 : 0 ≤ loss n y)
    (hd1 : loss n y < 1) (hdy : 1 ≤ loss n y * y)
    (hp : ∀ p ∈ P, y < p) (hP : P.Nonempty) (hD : P.card ≤ 2 ^ D) :
    Bound n y D P := by
  induction D generalizing P with
  | zero =>
    have hpos := card_pos.mpr hP
    rw [pow_zero] at hD
    intro l F hl hF
    exact leaf (P := P) (D := 0) hd0 hd1 (by omega) hl hF
  | succ D ih =>
    intro l F hl hF
    by_cases hc : P.card = 1
    · exact leaf (D := D+1) hd0 hd1 hc hl hF
    have hpos := card_pos.mpr hP
    obtain ⟨A, B, rfl, hd, ha, hb, hda, hdb⟩ := halves (by omega) hD
    exact step hg hy hd0 hd1 hdy hd hP hp hD
      (ih (fun p h => hp p (mem_union_left _ h)) ha hda)
      (ih (fun p h => hp p (mem_union_right _ h)) hb hdb) hl hF

end Unity.RoughTree
end
