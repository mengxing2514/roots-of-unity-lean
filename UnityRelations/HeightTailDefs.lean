module

public import UnityRelations.HeightModuliBasic
public import UnityRelations.MiddleScanDefs

/-!
The remaining counting problem after the high and middle components,
their multiplicities, and the final coefficient are known.
-/

@[expose] public section
noncomputable section

namespace Unity.HeightTail
open Unity.HeightModuli Unity.RoughConnected

def TailBound (K : ℝ) (P H N : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (g : ι → ℂ), Function.Injective g →
    (∀ i, g i ^ n P N = 1) → ∀ E : ι → Multiset ℂ,
    (∀ i, ∀ x ∈ E i, x ^ m P N = 1) → (∑ i, (E i).card) = N - 1 →
    ∀ (β : ℂ) (F : Finset (ι → Multiset ℂ)),
      (∀ M ∈ F, ∃ L : ι → MiddleScan.Row,
        (∀ i, (L i).map Prod.fst = M i) ∧
        (∀ i, (M i).map (proj (m P N) (d P N)) = E i) ∧
        (∀ i, ∀ z ∈ L i, z.1 ^ (m P N * d P N) = 1 ∧
          0 < z.2.natAbs ∧ z.2.natAbs ≤ H) ∧
        (∀ i, MiddleScan.NoZero (L i)) ∧
        (∑ i, g i * MiddleScan.value (L i)) = β) →
      (F.card : ℝ) ≤ (K * Real.log (2 * (P : ℝ))) ^ (N - 1)

def Uniform : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ H N : ℕ,
    1 ≤ H → H ≤ 2 ^ r → 2 ≤ N → TailBound K (2 ^ r) H N

end Unity.HeightTail
