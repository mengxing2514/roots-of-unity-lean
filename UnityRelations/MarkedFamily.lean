module

public import UnityRelations.MarkedWitness
public import UnityRelations.RateCert

@[expose] public section

/-! The finite witness has mass strictly above one at 20/59. -/
noncomputable section
namespace Unity.Marked

theorem witness_mass : 1 < ∑ s ∈ witness.words, (20 / 59 : ℝ) ^ s.card := by
  apply mass_real
  rw [poly_witness]
  exact Small.mass_gt

theorem exists_family : ∃ n : ℕ, 0 < n ∧ ∃ F : Family n,
    1 < ∑ s ∈ F.words, (20 / 59 : ℝ) ^ s.card :=
  ⟨223092870, by decide, witness, witness_mass⟩

end Unity.Marked
end
