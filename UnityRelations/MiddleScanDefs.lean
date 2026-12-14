module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Powerset

/-!
# Changing the reference row on one middle axis

Each letter contains the remaining root and its signed integer
coefficient. The current digit is restored by multiplying the root
by its row value. The zero index has no child terms.
-/

@[expose] public section

noncomputable section
namespace Unity.MiddleScan
open Finset
open scoped Classical

abbrev Letter := ℂ × ℤ
abbrev Row := Multiset Letter

def value (L : Row) : ℂ := (L.map fun z => (z.2 : ℂ) * z.1).sum

def NoZero (L : Row) : Prop := ∀ V ≤ L, V ≠ 0 → value V ≠ 0

def negate (z : Letter) : Letter := (z.1,-z.2)

def child (A B : Row) : Row := A + B.map negate

def digit (u : ℂ) (z : Letter) : Letter := (u*z.1,z.2)

variable {p : ℕ}

def restore (u : Fin p → ℂ) (X : Fin p → Row) : Row :=
  ∑ i, (X i).map (digit (u i))

def retiredSize (T : Fin p → Row) : ℕ := ∑ i, (T i).card

def prefixCoeff (u : Fin p → ℂ) (e : Fin p → Fin p) (j : Fin p) : ℂ :=
  ∑ i ∈ univ.filter (fun i => i < j ∧ i ≠ e j), u i

/-- The result of a scan, including the information used to recover
the original rows and to bound the cost of the retired terms. -/
structure Scan [NeZero p] (u : Fin p → ℂ) (X : Fin p → Row) where
  A : Fin p → Row
  B : Fin p → Row
  T : Fin p → Row
  e : Fin p → Fin p
  A_zero : A 0 = 0
  B_zero : B 0 = 0
  earlier : ∀ j, 0 < j → e j < j
  split : ∀ i, X i = T i + A i + ∑ j ∈ univ.filter (fun j => e j = i), B j
  child_ok : ∀ j, NoZero (child (A j) (B j))
  difference : ∀ j, value (X j) - value (X 0) =
    value (child (A j) (B j)) - ∑ i ∈ univ.filter (fun i => i < j), value (B i)
  weighted : ∑ j, j.val * (B j).card ≤ (X 0).card + retiredSize T
  late : ∑ j ∈ univ.filter (fun j => 2 ≤ j.val), (B j).card ≤ retiredSize T
  positive : 0 < retiredSize T ↔ ∃ j, 2 ≤ j.val ∧ B j ≠ 0
  retired : ∑ i, u i * value (T i) =
    ∑ j ∈ univ.filter (fun j => 2 ≤ j.val), prefixCoeff u e j * value (B j)
  retired_ok : NoZero (restore u T)

end Unity.MiddleScan
end
