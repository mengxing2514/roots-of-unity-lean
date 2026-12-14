module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

/-!
# Collision probabilities for sums of uniform samples

The sample map need not be injective. Multiplicities are counted on
the indexing type before any passage to its image.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset
open scoped Classical

variable {α V : Type*} [Fintype α]

def C : ℝ := 1000000

theorem C_pos : 0 < C := by norm_num [C]

def pairs (x : α → V) : ℕ :=
  (univ.filter fun p : α × α => x p.1 = x p.2).card

def draw [AddCommMonoid V] (x : α → V) (q : ℕ) (u : Fin q → α) : V :=
  ∑ i, x (u i)

def collision [AddCommMonoid V] (x : α → V) (q : ℕ) : ℝ :=
  (pairs (draw x q) : ℝ) / (Fintype.card α : ℝ)^(2*q)

end Unity.LeafEnergy
end
