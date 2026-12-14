module

public import UnityRelations.CyclotomicSliceDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Fintype.Pi

/-! # Low row sums with a common high weighted sum -/

@[expose] public section
namespace Unity.LeafGeometry
open Unity.CyclotomicSlice

def Bound (C : ℝ) (P : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {n d m : ℕ} [Fintype (R d)],
    Squarefree n → Squarefree d → n.Coprime d →
    (∀ p ∈ n.primeFactors, P^20 < p) → (∀ p ∈ d.primeFactors, p ≤ P) →
    ∀ (g : ι → ℂ), Function.Injective g → (∀ i, (g i)^n = 1) →
    ∀ (A : Finset (ι → ℂ)) (z : ℂ), (∀ v ∈ A, ∑ i, g i * v i = z) →
    (∀ v ∈ A, ∃ a : ι → R d → ℤ, (∀ i, v i = ∑ x, (a i x : ℂ) * (x : ℂ)) ∧
      (∑ i, ∑ x, (a i x : ℝ)^2) ≤ (P : ℝ)^6*m) →
    (A.card : ℝ) ≤ Real.exp (C*((m : ℝ) + Fintype.card ι))

end Unity.LeafGeometry
