import UniformCount.EntropyScoreBase
import PFR.ImprovedPFR
import PFR.Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Constructions.SubmoduleQuotient
import Mathlib.Algebra.Field.ZMod

/-!
The entropy form of PFR on a finite vector space over the field with two elements.
The weighted statement uses natural logarithms, as in the PFR library.
-/

open MeasureTheory ProbabilityTheory Function
open scoped Classical

namespace UniformCount
noncomputable section
namespace LocalPFR

variable {Ω Ω' G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Finite G]

theorem log_card (V : Submodule (ZMod 2) G) :
    Real.log (Nat.card V : ℝ) = (Module.finrank (ZMod 2) V : ℝ) * Real.log 2 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card,
    ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

section Measure

variable [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- After conditioning on the coset, subtraction of a uniform element retains
at least the entropy of that uniform element. -/
theorem quotient_rdist_le {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → G} {U : Ω' → G} (hX : Measurable X) (hU : Measurable U)
    {V : Submodule (ZMod 2) G} (hu : IsUniform (V : Set G) U ν) :
    2 * H[V.mkQ ∘ X; μ] + H[U; ν] - H[X; μ] ≤ 2 * d[X; μ # U; ν] := by
  obtain ⟨ρ, X', U', _, hX', hU', hind, idX, idU, _, _⟩ :=
    independent_copies_finiteRange hX hU μ ν
  have hu' := hu.of_identDistrib idU.symm .of_discrete
  have hcond : H[U'; ρ] ≤ H[X' - U' | V.mkQ ∘ X'; ρ] := calc
    _ = H[U' | X'; ρ] := (hind.symm.condEntropy_eq_entropy hU' hX').symm
    _ = H[X' - U' | X'; ρ] := (condEntropy_sub_left hU' hX').symm
    _ ≤ _ := condEntropy_comp_ge ρ hX' (hX'.sub hU') V.mkQ
  have hmem : ∀ᵐ w ∂ρ, U' w ∈ V := hu'.measure_preimage_compl
  have hsum : H[V.mkQ ∘ X'; ρ] + H[U'; ρ] ≤ H[X' - U'; ρ] := calc
    _ ≤ H[V.mkQ ∘ X'; ρ] + H[X' - U' | V.mkQ ∘ X'; ρ] := add_le_add_right hcond _
    _ = H[⟨X' - U', V.mkQ ∘ X'⟩; ρ] :=
      (chain_rule ρ (hX'.sub hU') .of_discrete).symm
    _ = H[⟨X' - U', V.mkQ ∘ (X' - U')⟩; ρ] := by
      apply IdentDistrib.entropy_congr
      apply IdentDistrib.of_ae_eq (Measurable.aemeasurable .of_discrete)
      filter_upwards [hmem] with w hw
      have hz : V.mkQ (U' w) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hw
      simp [comp_apply, hz]
    _ = _ := entropy_prod_comp (hX'.sub hU') ρ V.mkQ
  rw [← (idX.comp (measurable_of_countable V.mkQ)).entropy_congr,
    ← idX.entropy_congr, ← idU.entropy_congr, ← idX.rdist_congr idU,
    hind.rdist_eq hX' hU']
  linarith only [hsum]

/-- The identical-input case of entropic PFR with the sum bound 10. -/
theorem exists_subspace {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → G} (hX : Measurable X) :
    ∃ V : Submodule (ZMod 2) G,
      (2 * H[V.mkQ ∘ X; μ] + (Module.finrank (ZMod 2) V : ℝ) * Real.log 2 - H[X; μ]
          ≤ 10 * d[X; μ # X; μ]) ∧
      H[V.mkQ ∘ X; μ] ≤ 10 * d[X; μ # X; μ] ∧
      |H[X; μ] - (Module.finrank (ZMod 2) V : ℝ) * Real.log 2| ≤
        10 * d[X; μ # X; μ] := by
  let : MeasureSpace Ω := ⟨μ⟩
  let : IsProbabilityMeasure (ℙ : Measure Ω) := ‹IsProbabilityMeasure μ›
  let p : refPackage Ω Ω G := ⟨X, X, hX, hX, 1/8, by norm_num, by norm_num⟩
  obtain ⟨V, Ω', mΩ', U, _, hU, hu, hdist, -, -⟩ :=
    entropic_PFR_conjecture_improv p rfl
  have h : 2 * d[X; μ # U; ℙ] ≤ 10 * d[X; μ # X; μ] := by
    rw [two_mul]
    exact hdist
  have hfin : Set.Finite (V : Set G) := Set.toFinite _
  have hdim : H[U] = (Module.finrank (ZMod 2) V : ℝ) * Real.log 2 := by
    rw [hu.entropy_eq' hfin hU, ← Nat.card_coe_set_eq]
    exact log_card V
  refine ⟨V, ?_, ?_, ?_⟩
  · rw [← hdim]
    exact (quotient_rdist_le hX hU hu).trans h
  · exact (ent_of_proj_le (H := V.toAddSubgroup) hX hU hfin hu).trans h
  · rw [← hdim]
    exact (diff_ent_le_rdist hX hU).trans h

end Measure

end LocalPFR
end
end UniformCount
