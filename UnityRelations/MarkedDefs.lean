module

public import UnityRelations.WordDefs
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! Finite families for the marked splitting construction. -/
noncomputable section
namespace Unity.Marked

open Unity.Words Polynomial
open scoped Classical

/-- The roots are distinct, and all have order dividing the indicated conductor. -/
structure Family (n : ℕ) where
  words : Finset (Multiset ℂ)
  good : ∀ s ∈ words, OnRoots n s ∧ Free s ∧ s.sum = 1 ∧ s.Nodup
  single : {1} ∈ words

/-- A family of rows with a common sum and a prescribed pair. -/
structure Extra (n : ℕ) where
  β : ℂ
  words : Finset (Multiset ℂ)
  good : ∀ s ∈ words, OnRoots n s ∧ Free s ∧ s.sum = β ∧ s.Nodup
  pair : Multiset ℂ
  pair_mem : pair ∈ words
  pair_shape : ∃ z : ℂ, pair = {1, z}

def hasOne (s : Multiset ℂ) : Prop := ∃ t ≤ s, t.sum = 1

def blocked (A : Finset (Multiset ℂ)) : Finset (Multiset ℂ) :=
  A.filter hasOne

def weight (A : Finset (Multiset ℂ)) : Polynomial ℚ :=
  ∑ s ∈ A, X ^ s.card

def poly {n : ℕ} (F : Family n) : Polynomial ℚ := weight F.words

/-- One step using a new prime `p = d + 1`. -/
def update (F : Polynomial ℚ) (d : ℕ) : Polynomial ℚ :=
  F + derivative F * (F ^ d - (F - X) ^ d)

/-- Contribution of one additional family of seven rows. -/
def bonus (H B : Polynomial ℚ) : Polynomial ℚ :=
  C (1 / 7 : ℚ) * derivative (H ^ 7 - (H - X ^ 2) ^ 7 - B ^ 7 + (B - X ^ 2) ^ 7)

end Unity.Marked
end
