module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Translated square averages on a finite cyclic group. -/

@[expose] public section
noncomputable section

namespace Unity.ProgressionVariance

variable {m : ℕ}

/-- The two differences generate the unit ideal. -/
def Good (B C : ZMod m) : Prop := ∃ u v : ZMod m, u*B + v*C = 1

instance goodDecidable (B C : ZMod m) : Decidable (Good B C) :=
  Classical.propDecidable _

def point (A B C : ZMod m) (j k : ℕ) : ZMod m :=
  A + (j : ZMod m) * B + (k : ZMod m) * C

variable [NeZero m]

def avg (f : ZMod m → ℂ) : ℂ := (∑ a, f a) / (m : ℂ)

def window (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (A B C : ZMod m) : ℂ :=
  (∑ j : Fin T, ∑ k : Fin T, f (point A B C (j₀ + j.val) (k₀ + k.val))) / (T : ℂ)^2

end Unity.ProgressionVariance
