module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite random integer evaluations on the low roots. -/

@[expose] public section
noncomputable section
namespace Unity.ProbeMap
open Finset
open scoped Classical

/-- One finite sample space works simultaneously for all coprime high
orders and all finite lists, with repetitions allowed. -/
def Probe (d : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 3 * (d : ℝ) / d.totient ∧
    ∃ Ω : Type, ∃ _ : Fintype Ω, Nonempty Ω ∧ ∃ L : Ω → ℂ → ℤ,
      (∀ ω z, z ^ d = 1 → (L ω z).natAbs ≤ q) ∧
      ∀ {n : ℕ}, 0 < n → n.Coprime d →
      ∀ {ι : Type} [Fintype ι] (x y : ι → ℂ) (c : ι → ℤ),
        (∀ i, x i ^ n = 1) → (∀ i, y i ^ d = 1) →
        ((∑ i, (c i : ℂ) * (x i * y i)) = 0 →
          ∀ ω, (∑ i, (c i : ℂ) * (x i * (L ω (y i) : ℂ))) = 0) ∧
        ((∑ i, (c i : ℂ) * (x i * y i)) ≠ 0 →
          Fintype.card Ω ≤ 4 * (univ.filter (fun ω =>
            (∑ i, (c i : ℂ) * (x i * (L ω (y i) : ℂ))) ≠ 0)).card)

end Unity.ProbeMap
end
