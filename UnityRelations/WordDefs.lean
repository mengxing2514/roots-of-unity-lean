module

public import UnityRelations.RootColour

@[expose] public section

/-!
Finite families of representations by actual complex roots. No ordering
is imposed on equal terms. All sum bounds are statements about finite
samples, including samples of multisets of different cardinalities.
-/
namespace Unity.Words

def OnRoots (n : ℕ) (s : Multiset ℂ) : Prop := ∀ z ∈ s, z ^ n = 1

def Free (s : Multiset ℂ) : Prop :=
  ∀ a : Multiset ℂ, a ≤ s → a ≠ 0 → a.sum ≠ 0

def Dom (n : ℕ) (w : ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ (β : ℂ) (W : Finset (Multiset ℂ)),
    (∀ s ∈ W, OnRoots n s ∧ Free s ∧ s.sum = β) →
      ∑ s ∈ W, w ^ s.card ≤ f β

def OneBound (n : ℕ) (w : ℝ) : Prop := Dom n w (fun _ => 1)

end Unity.Words
