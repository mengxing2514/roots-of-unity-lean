module

public import UnityRelations.RootColour
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Fintype.BigOperators

/-!
## Variable witnesses in Theorems 1.4 and 1.5

The objects in these sets are ordered tuples of roots. A coefficient
vector witnesses membership, so two witnesses cannot count a tuple twice.
A common exponent with allowed prime factors is equivalent to the same
condition on the order of a root.
-/

@[expose] public section

namespace Unity.Variable

def RootOn (P : Set ℕ) (z : ℂ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ z ^ m = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P

def Normalized {k : ℕ} (z : Fin k → ℂ) : Prop :=
  ∀ i : Fin k, i.val + 1 = k → z i = 1

def Minimal {k : ℕ} (w : Fin k → ℂ) : Prop :=
  (∑ i, w i) = 0 ∧ ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
    (∑ i ∈ I, w i) ≠ 0

def Rational (P : Set ℕ) (k : ℕ) : Set (Fin k → ℂ) :=
  {z | Normalized z ∧ (∀ i, RootOn P (z i)) ∧
    ∃ b : Fin k → ℚ, (∀ i, b i ≠ 0) ∧ Minimal (fun i => (b i : ℂ) * z i)}

def ExactOrder {k : ℕ} (m : ℕ) (z : Fin k → ℂ) : Prop :=
  0 < m ∧ (∀ i, z i ^ m = 1) ∧ ∀ n : ℕ, (∀ i, z i ^ n = 1) → m ∣ n

def Single (P : Set ℕ) (k m : ℕ) : Set (Fin k → ℂ) :=
  {z | z ∈ Rational P k ∧ Function.Injective z ∧ ExactOrder m z}

def Bounded (H k : ℕ) : Set (Fin k → ℂ) :=
  {z | Normalized z ∧ (∀ i, RootColour.IsRoot (z i)) ∧
    ∃ b : Fin k → ℤ, (∀ i, b i ≠ 0 ∧ (b i).natAbs ≤ H) ∧
      Minimal (fun i => (b i : ℂ) * z i)}

def Distinct (H k : ℕ) : Set (Fin k → ℂ) :=
  {z | Normalized z ∧ (∀ i, RootColour.IsRoot (z i)) ∧ Function.Injective z ∧
    ∃ b : Fin k → ℤ, (∀ i, b i ≠ 0 ∧ (b i).natAbs ≤ H) ∧
      (∀ i : Fin k, i.val + 1 = k → b i = -1) ∧
      Minimal (fun i => (b i : ℂ) * z i)}

theorem RootOn.isRoot {P : Set ℕ} {z : ℂ} (h : RootOn P z) : RootColour.IsRoot z := by
  obtain ⟨m, hm, hz, _⟩ := h
  exact ⟨m, hm, hz⟩

@[simp] theorem rootOn_univ {z : ℂ} : RootOn Set.univ z ↔ RootColour.IsRoot z := by
  constructor
  · exact RootOn.isRoot
  · rintro ⟨m, hm, hz⟩
    exact ⟨m, hm, hz, fun _ _ _ => Set.mem_univ _⟩

theorem single_subset (P : Set ℕ) (k m : ℕ) : Single P k m ⊆ Rational P k :=
  fun _ h => h.1

theorem distinct_subset (H k : ℕ) : Distinct H k ⊆ Bounded H k := by
  rintro z ⟨hn, hr, _, b, hb, _, hw⟩
  exact ⟨hn, hr, b, hb, hw⟩

theorem bounded_subset (H k : ℕ) : Bounded H k ⊆ Rational Set.univ k := by
  rintro z ⟨hn, hr, b, hb, hw⟩
  refine ⟨hn, fun i => rootOn_univ.mpr (hr i), fun i => b i, ?_, ?_⟩
  · exact fun i => Int.cast_ne_zero.mpr (hb i).1
  · simpa only [Rat.cast_intCast] using hw

end Unity.Variable
