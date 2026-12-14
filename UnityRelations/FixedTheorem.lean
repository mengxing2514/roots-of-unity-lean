module

public import UnityRelations.PrimeWordBound
public import UnityRelations.SingleTarget
import PFR.WeakPFR

/-!
## Theorem 1.1. Uniform exponential bounds

The only external dimension result needed for the entropy argument is
`weak_PFR_int`. It uses the difference set itself and the integer rank of
the direction module. In particular, no choice of a lattice basis changes
the constants.
-/

@[expose] public section
namespace Unity

/-- The integer difference-set theorem in every Cartesian power. -/
theorem dimension_bound (G : Type) [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G] :
    EntropyGain.GGMT G := by
  intro n A hA hn K hk
  exact weak_PFR_int hn hk

/-- Weighted bound on products of fresh prime axes, uniform in all labels. -/
theorem odd_model : ∃ C : ℕ, 0 < C ∧ WeightedField.OddModel C :=
  WeightedField.odd_model_of_dimension dimension_bound

/-- Theorem 1.1. The same positive integer works for all targets,
lengths, coefficient fields, conductors and coefficient lists. -/
theorem theorem_1_1 : ∃ C : ℕ, 0 < C ∧ RootColour.CountBound C ∧ WeightedField.FixedBound C := by
  obtain ⟨C, h, h'⟩ := WeightedField.fixed_of_odd_model odd_model
  exact ⟨C, h.one_le, h, h'⟩

/-- The finite counting problem on the primorial of length plus one. -/
theorem unit_bound : ∃ C : ℕ, Words.UnitBound C := by
  obtain ⟨C, _, hc, _⟩ := theorem_1_1
  exact Words.unit_iff_uniform.mpr ⟨C, hc⟩

/-- The qualitative colouring consequence of the prescribed-sum theorem. -/
theorem finite_colouring :
    ∃ m : ℕ, ∃ colour : RootColour.Root → Fin m, ∀ i,
      Set.InjOn (fun s : Finset RootColour.Root => ∑ x ∈ s, x.val)
        {s | ∀ x ∈ s, colour x = i} := by
  obtain ⟨C, _, hc, _⟩ := theorem_1_1
  exact ⟨8 * C, RootColour.finite_root_colouring hc⟩

end Unity
