module

public import UnityRelations.MiddleScanDefs
public import UnityRelations.CyclotomicSliceDefs
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rows split at large multiplicity

The record stores a row index, a root, its multiplicity and the sum
of all signed coefficients on that root. No ordering of the letters
or of the large roots is part of the record.
-/

@[expose] public section
noncomputable section

namespace Unity.LeafHeavy
open Unity.MiddleScan Finset
open scoped Classical

variable {ι : Type*}

/-- The hypotheses on the input of a leaf. -/
structure Valid [Fintype ι] (d H m : ℕ) (L : ι → Row) : Prop where
  root : ∀ i, ∀ z ∈ L i, z.1 ^ d = 1
  coeff : ∀ i, ∀ z ∈ L i, 0 < z.2.natAbs ∧ z.2.natAbs ≤ H
  total : ∑ i, (L i).card = m

def mult (M : Row) (x : ℂ) : ℕ := (M.map Prod.fst).count x

def fibre (M : Row) (x : ℂ) : Row := M.filter fun z => x = z.1

def coeff (M : Row) (x : ℂ) : ℤ := ((fibre M x).map Prod.snd).sum

def heavy (P : ℕ) (L : ι → Row) (i : ι) : Row :=
  (L i).filter fun z => P ^ 2 < mult (L i) z.1

def light (P : ℕ) (L : ι → Row) (i : ι) : Row :=
  (L i).filter fun z => ¬P ^ 2 < mult (L i) z.1

abbrev Entry (ι : Type*) := Σ _ : ι, ℂ × ℕ × ℤ

def recordRow (M : Row) : Finset (ℂ × ℕ × ℤ) :=
  (M.map Prod.fst).toFinset.image fun x => (x, mult M x, coeff M x)

def R [Fintype ι] (P : ℕ) (L : ι → Row) : Finset (Entry ι) :=
  univ.sigma fun i => recordRow (heavy P L i)

def sums (L : ι → Row) : ι → ℂ := fun i => value (L i)

def qsum {q : ℕ} (L : Fin q → ι → Row) : ι → ℂ :=
  ∑ j, sums (L j)

end Unity.LeafHeavy
end
