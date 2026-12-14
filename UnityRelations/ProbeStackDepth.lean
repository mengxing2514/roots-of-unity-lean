module

public import UnityRelations.ProbeStackDefs
public import Mathlib.Order.Monotone.Basic

@[expose] public section

/-!
# Depth in a monotone stack

After removing all earlier gaps no larger than the current one, the
last remaining element is the left boundary. Inserting the new gap
increases the depth there by one. Consequently the depth sequence
alone determines the nearest strictly larger gaps.
-/
namespace Unity.ProbeStack

def depth (s : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => depth s p (left s p (i+1)) + 1
termination_by i => i
decreasing_by exact left_lt s p (Nat.succ_pos _)

variable {s i j k : ℕ} {p : ℕ → ℕ}

theorem depth_parent (s : ℕ) (p : ℕ → ℕ) (hi : 0 < i) :
    depth s p i = depth s p (left s p i) + 1 := by
  cases i with
  | zero => omega
  | succ i => rw [depth]

/-- A larger gap that was never removed is below the top of the stack. -/
theorem depth_ancestor (s : ℕ) (hj : 0 < j) (hji : j < i)
    (h : ∀ t, j < t → t ≤ i → p t < p j) : depth s p j < depth s p i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hl := le_left s hj hji (h i hji le_rfl)
    have hu := left_lt s p (hj.trans hji)
    rw [depth_parent s p (hj.trans hji)]
    rcases hl.eq_or_lt with he | he
    · rw [← he]
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih _ hu he (fun t ht ht' => h t ht (ht'.trans hu.le)))

/-- All positions strictly between a gap and its parent have depth
at least the depth of the gap. -/
theorem depth_between (hl : left s p i < k) (hk : k ≤ i) :
    depth s p i ≤ depth s p k := by
  have hi : 0 < i := by omega
  rw [depth_parent s p hi]
  by_cases h : left s p i = 0
  · rw [h,depth,depth_parent s p (show 0 < k by omega)]
    omega
  apply depth_ancestor s (Nat.pos_of_ne_zero h) hl
  exact fun t ht ht' =>
    ((left_le_iff s p i _).mp le_rfl t ht (ht'.trans hk)).trans_lt (left_larger (by omega))

theorem depth_step (s : ℕ) (p : ℕ → ℕ) (i : ℕ) :
    depth s p (i+1) ≤ depth s p i + 1 := by
  have h := left_lt s p (Nat.succ_pos i)
  rcases (Nat.le_of_lt_succ h).eq_or_lt with he | hl
  · rw [depth_parent s p (Nat.succ_pos i),he]
  · exact (depth_between hl (Nat.le_succ i)).trans (Nat.le_succ _)

theorem depth_le (s : ℕ) (p : ℕ → ℕ) (i : ℕ) : depth s p i ≤ i := by
  induction i with
  | zero => rw [depth]
  | succ i ih => exact (depth_step s p i).trans (Nat.succ_le_succ ih)

/-- Slot i is the cumulative number of pushes and pops after step i.
The slot at zero is a sentinel. -/
def slot (s : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ := 2*i - depth s p i

theorem slot_strict (s : ℕ) (p : ℕ → ℕ) : StrictMono (slot s p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := depth_step s p i
  have := depth_le s p i
  unfold slot
  omega

end Unity.ProbeStack
