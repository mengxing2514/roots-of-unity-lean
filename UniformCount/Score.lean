import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Binary subset sums. Multisets distinguish the number of occurrences of a value.
In `BitScore`, entropy is measured in bits.
-/

namespace UniformCount

noncomputable section

def IndependentSums {ι : Type} (s : Finset ι) (v : ι → ℂ) : Prop :=
  ∀ a b : Finset ι, a ⊆ s → b ⊆ s → (∑ i ∈ a, v i) = (∑ i ∈ b, v i) → a = b

def bag {ι : Type} (s : Finset ι) (v : ι → ℂ) : Multiset ℂ :=
  s.val.map v

structure BitScore where
  H : Multiset ℂ → ℝ
  empty : H 0 = 0
  mono : ∀ {A B : Multiset ℂ}, A ≤ B → H A ≤ H B
  step : ∀ (v : ℂ) (A : Multiset ℂ), H (v ::ₘ A) - H A ≤ 1
  diminishing : ∀ (v : ℂ) {A B : Multiset ℂ}, A ≤ B →
    H (v ::ₘ B) - H B ≤ H (v ::ₘ A) - H A
  independent : ∀ {ι : Type} (s : Finset ι) (v : ι → ℂ),
    IndependentSums s v → H (bag s v) = (s.card : ℝ)

namespace BitScore

variable (F : BitScore)

def delta (v : ℂ) (A : Multiset ℂ) : ℝ := F.H (v ::ₘ A) - F.H A

theorem nonneg (A : Multiset ℂ) : 0 ≤ F.H A := by
  rw [← F.empty]
  exact F.mono (Multiset.zero_le A)

theorem delta_nonneg (v : ℂ) (A : Multiset ℂ) : 0 ≤ F.delta v A :=
  sub_nonneg.mpr (F.mono (Multiset.le_cons_self A v))

theorem delta_le_one (v : ℂ) (A : Multiset ℂ) : F.delta v A ≤ 1 := F.step v A

theorem delta_anti (v : ℂ) {A B : Multiset ℂ} (h : A ≤ B) :
    F.delta v B ≤ F.delta v A := F.diminishing v h

theorem le_card (A : Multiset ℂ) : F.H A ≤ (A.card : ℝ) := by
  induction A using Multiset.induction_on with
  | empty => simp [F.empty]
  | cons v A ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith [F.step v A]

end BitScore
end
end UniformCount
