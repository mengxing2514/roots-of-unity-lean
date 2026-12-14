module

public import UnityRelations.ProbeMapDefs
public import UnityRelations.ProbeBlockDefs

/-!
A support consists of distinct high factors. The list representing an
individual coefficient vector may contain repetitions.
-/

@[expose] public section
noncomputable section

namespace Unity.ProbeSupport
open Finset
open scoped Classical

def Valid (m d H n : ℕ) (S : Finset ℂ) : Prop :=
  1 ∈ S ∧ (∀ z ∈ S, z ^ m = 1) ∧
    ∃ k ≤ n, ∃ (x y : Fin k → ℂ) (c : Fin k → ℤ),
      univ.image x = S ∧ (∀ i, y i ^ d = 1) ∧ (∀ i, (c i).natAbs ≤ H) ∧
      (∑ i, (c i : ℂ) * (x i * y i)) = 0 ∧
      ∀ T : Finset ℂ, T ⊆ S → T.Nonempty → T ≠ S →
        (∑ i ∈ univ.filter (fun i => x i ∈ T), (c i : ℂ) * (x i * y i)) ≠ 0

def Bound (C : ℕ) : Prop :=
  ∀ H P m d n : ℕ, 1 ≤ H → (2 * H) ^ C ≤ P → Squarefree m → Squarefree d →
    m.Coprime d → (∀ p ∈ m.primeFactors, P < p) → (∀ p ∈ d.primeFactors, p ≤ P) →
    ∀ W : Finset (Finset ℂ), (∀ S ∈ W, Valid m d H n S) → W.card ≤ C ^ n

theorem Valid.card_le {m d H n : ℕ} {S : Finset ℂ} (h : Valid m d H n S) : S.card ≤ n := by
  obtain ⟨_, _, k, hk, x, _, _, rfl, _⟩ := h
  exact card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact hk)

end Unity.ProbeSupport
