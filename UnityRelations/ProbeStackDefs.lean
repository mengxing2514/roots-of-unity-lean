module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Intervals cut out by larger gaps

Gap i lies between leaves i-1 and i. Gap indices run from 1 to s-1.
The two boundary indices are 0 and s. Equal values belong to the
same interval and never delimit one another.
-/

namespace Unity.ProbeStack
open Finset

def left (_s : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((range i).filter fun k => 0 < k ∧ p i < p k).sup id

def reverse (s : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ := p (s-i)

def right (s : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  s - left s (reverse s p) (s-i)

variable {s i j : ℕ} {p : ℕ → ℕ}

theorem left_lt (s : ℕ) (p : ℕ → ℕ) (hi : 0 < i) : left s p i < i := by
  apply (Finset.sup_lt_iff hi).mpr
  exact fun _ hk => mem_range.mp (mem_filter.mp hk).1

theorem right_gt (p : ℕ → ℕ) (his : i < s) : i < right s p i := by
  have h := left_lt s (reverse s p) (show 0 < s-i by omega)
  unfold right
  omega

theorem right_le (s : ℕ) (p : ℕ → ℕ) (i : ℕ) : right s p i ≤ s := Nat.sub_le ..

theorem le_left (s : ℕ) (hj : 0 < j) (hji : j < i) (hp : p i < p j) :
    j ≤ left s p i :=
  Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hji,hj,hp⟩)

theorem left_le_iff (s : ℕ) (p : ℕ → ℕ) (i j : ℕ) :
    left s p i ≤ j ↔ ∀ k : ℕ, j < k → k ≤ i → p k ≤ p i := by
  constructor
  · intro h k hjk hki
    by_contra! hp
    have hne : k ≠ i := by intro he; rw [he] at hp; exact lt_irrefl _ hp
    exact hjk.not_ge ((le_left s (by omega) (lt_of_le_of_ne hki hne) hp).trans h)
  · intro h
    apply Finset.sup_le
    intro k hk
    obtain ⟨hki,_,hp⟩ := mem_filter.mp hk
    exact le_of_not_gt fun hjk => hp.not_ge (h k hjk (mem_range.mp hki).le)

theorem left_larger (h : 0 < left s p i) : p i < p (left s p i) := by
  have hi : 0 < i := by
    by_contra! hi
    have : i = 0 := by omega
    simp [this,left] at h
  have hlt := left_lt s p hi
  by_contra! hbad
  have hh : left s p i ≤ left s p i - 1 := by
    apply (left_le_iff s p _ _).mpr
    intro k hk hki
    rcases eq_or_ne k (left s p i) with rfl | hne
    · exact hbad
    exact (left_le_iff s p _ _).mp le_rfl k (by omega) hki
  omega

theorem right_gt_iff (p : ℕ → ℕ) (his : i < s) (hjs : j < s) :
    j < right s p i ↔ ∀ k : ℕ, i < k → k ≤ j → p k ≤ p i := by
  rw [show j < right s p i ↔ left s (reverse s p) (s-i) ≤ s-j-1 by unfold right; omega,
    left_le_iff]
  constructor
  · intro h k hik hkj
    have he := h (s-k) (by omega) (by omega)
    simp only [reverse,Nat.sub_sub_self (show k ≤ s by omega),Nat.sub_sub_self his.le] at he
    exact he
  · intro h k hjk hki
    rw [reverse,reverse,Nat.sub_sub_self his.le]
    by_cases he : k = s-i
    · rw [he,Nat.sub_sub_self his.le]
    exact h (s-k) (by omega) (by omega)

theorem right_larger (his : i < s) (h : right s p i < s) : p i < p (right s p i) := by
  unfold right at h ⊢
  have he := left_larger (s := s) (p := reverse s p) (i := s-i) (by omega)
  simpa only [reverse,Nat.sub_sub_self his.le] using he

/-- A leaf is inside the two recorded boundaries exactly when every
gap from it to leaf i has value at most the value of gap i. -/
theorem inside {s i : ℕ} (p : ℕ → ℕ) (hi : 1 ≤ i) (his : i < s) (j : Fin s) :
    left s p i ≤ j.val ∧ j.val < right s p i ↔
      ∀ k : ℕ, min i j.val < k → k ≤ max i j.val → p k ≤ p i := by
  rcases le_total i j.val with hij | hji
  · have hl := (left_lt s p hi).le.trans hij
    rw [and_iff_right hl,right_gt_iff p his j.isLt,min_eq_left hij,max_eq_right hij]
  · have hr := lt_of_le_of_lt hji (right_gt p his)
    rw [and_iff_left hr,left_le_iff,min_eq_right hji,max_eq_left hji]

end Unity.ProbeStack
