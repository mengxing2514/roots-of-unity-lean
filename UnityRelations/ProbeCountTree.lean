module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

/-!
# Counting by partial recovery along ordered coordinates

At a node the multiplier for the child containing a leaf is the ratio of
the two subtree sizes. The product along an entire path is the number of
leaves. Fixing a record allows only the multipliers at forced coordinates.
Their product, summed over all compatible leaves, costs at most the number
of leaves of the original tree.
-/

@[expose] public section

noncomputable section

namespace Unity.ProbeCount
open Finset
open scoped Classical

variable {α β γ τ ι : Type*} [LinearOrder ι]

/-- Each object consistent with this record and with the earlier
coordinates has the same value at the current coordinate. -/
def Forced (s : Finset α) (value : α → ι → β) (trials : α → Finset τ)
    (record : α → τ → γ) (x : α) (u : τ) (i : ι) : Prop :=
  ∀ y ∈ s, ∀ v ∈ trials y, record y v = record x u →
    (∀ j < i, value x j = value y j) → value x i = value y i

/-- The inverse relative size of the chosen branch. -/
def ratio (s : Finset α) (value : α → ι → β) (x : α) (i : ι) : ℚ :=
  let A := s.filter fun y => ∀ j < i, value x j = value y j
  (A.card : ℚ) / (A.filter fun y => value y i = value x i).card

def Decided (s : Finset α) (value : α → ι → β) (R : α → Prop) (x : α) (i : ι) : Prop :=
  ∀ y ∈ s, R y → (∀ j < i, value x j = value y j) → value x i = value y i

def factor (s : Finset α) (value : α → ι → β) (R : α → Prop) (x : α) (i : ι) : ℚ :=
  if Decided s value R x i then ratio s value x i else 1

variable {s : Finset α} {value : α → ι → β} {x : α} {i j : ι} {b : β}

theorem one_le_ratio (hx : x ∈ s) (value : α → ι → β) (i : ι) :
    1 ≤ ratio s value x i := by
  let A := s.filter fun y => ∀ j < i, value x j = value y j
  have hp : 0 < (A.filter fun y => value y i = value x i).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx, fun _ _ => rfl⟩,rfl⟩⟩
  exact (one_le_div (Nat.cast_pos.mpr hp)).mpr (Nat.cast_le.mpr (card_filter_le ..))

theorem one_le_factor (hx : x ∈ s) (value : α → ι → β) (R : α → Prop) (i : ι) :
    1 ≤ factor s value R x i := by
  unfold factor
  split
  · exact one_le_ratio hx value i
  · exact le_rfl

private theorem ratio_rest (hij : i < j) (hx : value x i = b) (s : Finset α) :
    ratio s value x j = ratio (s.filter fun y => value y i = b) value x j := by
  have he : (s.filter fun y => ∀ k < j, value x k = value y k) =
      (s.filter fun y => value y i = b).filter fun y => ∀ k < j, value x k = value y k := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1,(h.2 i hij).symm.trans hx⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  unfold ratio
  rw [he]

private theorem factor_rest (hij : i < j) (hx : value x i = b) (s : Finset α) (R : α → Prop) :
    factor s value R x j = factor (s.filter fun y => value y i = b) value R x j := by
  have he : Decided s value R x j ↔
      Decided (s.filter fun y => value y i = b) value R x j := by
    constructor
    · exact fun h y hy => h y (mem_filter.mp hy).1
    · exact fun h y hy hr hp => h y (mem_filter.mpr ⟨hy,(hp i hij).symm.trans hx⟩) hr hp
  unfold factor
  rw [if_congr he (ratio_rest hij hx s) rfl]

/-- Coordinates outside the index set have already been fixed. -/
private def Fixed (s : Finset α) (value : α → ι → β) (I : Finset ι) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i ∉ I, value x i = value y i

private theorem fixed_child {I : Finset ι} (h : Fixed s value I) (i : ι) (b : β) :
    Fixed (s.filter fun y => value y i = b) value (I.erase i) := by
  intro x hx y hy j hj
  obtain ⟨hsx,hx⟩ := mem_filter.mp hx
  obtain ⟨hsy,hy⟩ := mem_filter.mp hy
  by_cases he : j = i
  · subst j
    exact hx.trans hy.symm
  exact h x hsx y hsy j (fun hmem => hj (mem_erase.mpr ⟨he,hmem⟩))

private theorem ratio_first {I : Finset ι} (h : Fixed s value I)
    (hi : ∀ j ∈ I, i ≤ j) (hx : x ∈ s) (hb : value x i = b) :
    ratio s value x i = (s.card : ℚ) / (s.filter fun y => value y i = b).card := by
  have he : (s.filter fun y => ∀ j < i, value x j = value y j) = s :=
    filter_true_of_mem fun y hy j hj => h x hx y hy j (fun hjI => hj.not_ge (hi j hjI))
  unfold ratio
  rw [he,hb]

private theorem path_aux (I : Finset ι) (s : Finset α) (h : Fixed s value I)
    (hinj : Set.InjOn value ↑s) (hx : x ∈ s) :
    ∏ i ∈ I, ratio s value x i = (s.card : ℚ) := by
  induction I using Finset.strongInductionOn generalizing s with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · have he : s = {x} := eq_singleton_iff_unique_mem.mpr
        ⟨hx, fun y hy => hinj hy hx (funext fun j => h y hy x hx j (notMem_empty _))⟩
      simp [he]
    let i := I.min' hI
    have hi : i ∈ I := I.min'_mem hI
    have hmin : ∀ j ∈ I, i ≤ j := fun j hj => I.min'_le j hj
    let B := s.filter fun y => value y i = value x i
    have hxB : x ∈ B := mem_filter.mpr ⟨hx,rfl⟩
    have hrest : ∏ j ∈ I.erase i, ratio s value x j = (B.card : ℚ) := by
      refine Eq.trans (prod_congr rfl ?_) (ih _ (erase_ssubset hi) B
        (fixed_child h i (value x i)) (hinj.mono (filter_subset _ _)) hxB)
      intro j hj
      have hh := mem_erase.mp hj
      exact ratio_rest (lt_of_le_of_ne (hmin j hh.2) hh.1.symm) rfl s
    rw [← mul_prod_erase _ _ hi,hrest,ratio_first h hmin hx rfl]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨x,hxB⟩).ne')

theorem path [Fintype ι] (hinj : Set.InjOn value ↑s) (hx : x ∈ s) :
    ∏ i, ratio s value x i = (s.card : ℚ) :=
  path_aux univ s (fun _ _ _ _ j hj => (hj (mem_univ j)).elim) hinj hx

private theorem mass_aux (I : Finset ι) (s : Finset α) (h : Fixed s value I) (R : α → Prop) :
    ∑ x ∈ s.filter R, ∏ i ∈ I, factor s value R x i ≤ (s.card : ℚ) := by
  induction I using Finset.strongInductionOn generalizing s with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · simpa using (Nat.cast_le (α := ℚ)).mpr (card_filter_le s R)
    let i := I.min' hI
    have hi : i ∈ I := I.min'_mem hI
    have hmin : ∀ j ∈ I, i ≤ j := fun j hj => I.min'_le j hj
    let B := fun b => s.filter fun y => value y i = b
    have hrest (b : β) : ∑ x ∈ (B b).filter R, ∏ j ∈ I.erase i, factor s value R x j ≤
        ((B b).card : ℚ) := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (ih _ (erase_ssubset hi) (B b)
        (fixed_child h i b))
      intro x hx
      have hb : value x i = b := (mem_filter.mp (mem_filter.mp hx).1).2
      refine prod_congr rfl ?_
      intro j hj
      have hh := mem_erase.mp hj
      exact factor_rest (lt_of_le_of_ne (hmin j hh.2) hh.1.symm) hb s R
    by_cases forced : ∃ b, ∀ x ∈ s, R x → value x i = b
    · obtain ⟨b,hb⟩ := forced
      have he : s.filter R = (B b).filter R := by
        ext x
        simp only [B,mem_filter]
        exact ⟨fun h => ⟨⟨h.1,hb x h.1 h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      rw [he]
      rcases (B b).eq_empty_or_nonempty with hem | hne
      · simp [hem]
      calc
        _ = (s.card : ℚ) / (B b).card *
            (∑ x ∈ (B b).filter R, ∏ j ∈ I.erase i, factor s value R x j) := by
          rw [mul_sum]
          refine sum_congr rfl ?_
          intro x hx
          obtain ⟨hx,hxi⟩ := mem_filter.mp (mem_filter.mp hx).1
          have hd : Decided s value R x i :=
            fun y hy hr _ => hxi.trans (hb y hy hr).symm
          rw [← mul_prod_erase _ _ hi]
          exact congrArg (fun a => a * ∏ j ∈ I.erase i, factor s value R x j)
            ((ite_eq_left hd).trans (ratio_first h hmin hx hxi))
        _ ≤ (s.card : ℚ) / (B b).card * (B b).card :=
          mul_le_mul_of_nonneg_left (hrest b) (by positivity)
        _ = (s.card : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne')
    · let f := fun x => value x i
      let T := s.image f
      have ht : ∀ x ∈ s, f x ∈ T := fun x hx => mem_image_of_mem f hx
      have ht' : ∀ x ∈ s.filter R, f x ∈ T :=
        fun x hx => ht x (mem_filter.mp hx).1
      have he : ∑ b ∈ T, ((B b).card : ℚ) = (s.card : ℚ) := by
        have hc := card_eq_sum_card_fiberwise (s := s) (t := T) (f := f) ht
        simpa only [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℚ) hc.symm
      rw [← sum_fiberwise_of_maps_to ht']
      refine le_trans (sum_le_sum ?_) (le_of_eq he)
      intro b _
      have hf : ((s.filter R).filter fun x => f x = b) = (B b).filter R := by
        ext y
        simp only [mem_filter,B,f]
        exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm
      rw [hf]
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hrest b)
      intro x hx
      have hsx := (mem_filter.mp (mem_filter.mp hx).1).1
      have hd : ¬Decided s value R x i := by
        intro hd
        apply forced
        refine ⟨value x i, fun y hy hr => (hd y hy hr ?_).symm⟩
        exact fun j hj => h x hsx y hy j (fun hjI => hj.not_ge (hmin j hjI))
      have h1 : factor s value R x i = 1 := ite_eq_right hd
      rw [← mul_prod_erase _ _ hi,h1,one_mul]

/-- For a fixed record the total weight of all compatible leaves is at
most the size of the original family. -/
theorem mass [Fintype ι] (s : Finset α) (value : α → ι → β) (R : α → Prop) :
    ∑ x ∈ s.filter R, ∏ i, factor s value R x i ≤ (s.card : ℚ) :=
  mass_aux univ s (fun _ _ _ _ j hj => (hj (mem_univ j)).elim) R

end Unity.ProbeCount
end
