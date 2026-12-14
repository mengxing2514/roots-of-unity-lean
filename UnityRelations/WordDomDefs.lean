module

public import UnityRelations.FieldEmbeddingDefs

@[expose] public section
noncomputable section
namespace Unity.WeightedField

variable {D : IntermediateField ℚ ℂ} {n : ℕ} {ι : Type} {a : ι → ℂ}
    {M : Unity.Correlation.Model}

/-- Domination of every finite family of admissible labelled words
with the specified target and a common weight per occurrence. -/
def Dom (e : Embedding D n a M) (r : ℝ) : Prop :=
  ∀ (v : M.G) (A : Finset (Word ι)), (∀ s ∈ A, Good n a (e.emb v) s) →
    (∑ s ∈ A, r ^ s.card) ≤ M.f v

theorem Dom.mono {e : Embedding D n a M} {r r' : ℝ} (h : Dom e r)
    (hr' : 0 ≤ r') (hle : r' ≤ r) : Dom e r' := by
  intro v A hA
  exact (Finset.sum_le_sum fun s _ => pow_le_pow_left₀ hr' hle s.card).trans (h v A hA)

end Unity.WeightedField
end
