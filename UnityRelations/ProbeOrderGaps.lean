module

public import UnityRelations.ProbeOrderDigits
public import UnityRelations.ProbeStackDefs

/-!
Gap i separates positions i−1 and i. The prefix classes are intervals,
cut precisely by the neighboring gaps at or above the current threshold.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeOrder
open Finset Unity.ProbeStack
open scoped Classical

variable {m p s : ℕ} {z w : Fin s → ℂ}

def prev (i : Fin s) : Fin s := ⟨i.val - 1, by omega⟩

def gapAt (m : ℕ) (z : Fin s → ℂ) (i : Fin s) : ℕ :=
  Nat.find (show ∃ p, pref m (p+1) (z (prev i)) = pref m (p+1) (z i) from
    ⟨m, pref_end _ _ _⟩)

def gap (m : ℕ) (z : Fin s → ℂ) (l : ℕ) : ℕ :=
  if h : l < s then gapAt m z ⟨l, h⟩ else 0

theorem gap_le (i : Fin s) :
    gap m z i.val ≤ p ↔ pref m (p+1) (z (prev i)) = pref m (p+1) (z i) := by
  have he : gap m z i.val = gapAt m z i := by rw [gap, dite_eq_left i.isLt]
  rw [he]
  let h : ∃ p, pref m (p+1) (z (prev i)) = pref m (p+1) (z i) := ⟨m, pref_end _ _ _⟩
  exact ⟨fun hle => higher (Nat.find_spec h) (Nat.add_le_add_right hle 1),
    fun hp => Nat.find_min' h hp⟩

theorem gap_lt (hp : 0 < p) (i : Fin s) :
    gap m z i.val < p ↔ pref m p (z (prev i)) = pref m p (z i) := by
  cases p with
  | zero => omega
  | succ p => rw [Nat.lt_succ_iff, gap_le i]

private theorem runs_le {α : Type} [LinearOrder α] {f : Fin s → α}
    (hf : Monotone f) (i j : Fin s) (hij : i ≤ j) :
    f i = f j ↔ ∀ l : Fin s, i < l → l ≤ j → f (prev l) = f l := by
  constructor
  · intro he l hil hlj
    have hp : i ≤ prev l := by change i.val ≤ l.val - 1; omega
    exact le_antisymm (hf (show prev l ≤ l from Nat.sub_le _ _))
      ((hf hlj).trans (he.ge.trans (hf hp)))
  · intro h
    have hall (k : ℕ) (hk : k < s) (hi : i.val ≤ k) (hj : k ≤ j.val) :
        f i = f ⟨k, hk⟩ := by
      induction k with
      | zero => exact congrArg f (Fin.ext (show i.val = 0 by omega))
      | succ k ih =>
        rcases eq_or_lt_of_le hi with he | he
        · exact congrArg f (Fin.ext he)
        · have hstep := h ⟨k + 1, hk⟩ he hj
          exact (ih (by omega) (by omega) (by omega)).trans hstep
    exact hall j.val j.isLt hij le_rfl

private theorem runs {α : Type} [LinearOrder α] {f : Fin s → α}
    (hf : Monotone f) (i j : Fin s) :
    f i = f j ↔ ∀ l : Fin s, min i j < l → l ≤ max i j → f (prev l) = f l := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact runs_le hf i j h
  · rw [min_eq_right h, max_eq_left h, eq_comm (a := f i)]
    exact runs_le hf j i h

theorem same_interval (hz : Sorted m z) (hp : 0 < p) (i j : Fin s) :
    pref m p (z i) = pref m p (z j) ↔
      ∀ k : ℕ, min i.val j.val < k → k ≤ max i.val j.val → gap m z k < p := by
  rw [runs (hz.mono p hp) i j]
  constructor
  · intro h k hl hr
    let l : Fin s := ⟨k, by omega⟩
    apply (gap_lt hp l).mpr
    exact h l (by change min i.val j.val < k; exact hl)
      (by change k ≤ max i.val j.val; exact hr)
  · intro h l hl hr
    apply (gap_lt hp l).mp
    exact h _ hl hr

theorem same_class (hz : Sorted m z) (hw : Sorted m w) (hp : 0 < p)
    (hb : ∀ i : Fin s, gap m z i.val < p ↔ gap m w i.val < p) (i j : Fin s) :
    pref m p (z i) = pref m p (z j) ↔ pref m p (w i) = pref m p (w j) := by
  rw [same_interval hz hp i j, same_interval hw hp i j]
  constructor
  · intro h k hl hr
    exact (hb ⟨k, by omega⟩).mp (h k hl hr)
  · intro h k hl hr
    exact (hb ⟨k, by omega⟩).mpr (h k hl hr)

theorem in_boundary (hz : Sorted m z) (i j : Fin s) (hi : 1 ≤ i.val) :
    pref m (gap m z i.val + 1) (z i) = pref m (gap m z i.val + 1) (z j) ↔
    left s (gap m z) i.val ≤ j.val ∧ j.val < right s (gap m z) i.val := by
  rw [same_interval hz (Nat.succ_pos _) i j, inside _ hi i.isLt j]
  simp only [Nat.lt_succ_iff]

end Unity.ProbeOrder
