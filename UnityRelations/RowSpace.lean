module

public import UnityRelations.RowSpaceCount
public import UnityRelations.RowSpaceWitness
public import Mathlib.Data.Set.Card

/-!
# Rational subspace estimate for rows with repetitions

The only input is a count of independent sets. The conclusion covers
every finite family and also bounds the cardinality of the full set.
-/

@[expose] public section

noncomputable section
namespace Unity.RowSpace
open scoped Classical
open Module
variable {m : ℕ} {C ρ : ℝ} {W : Submodule ℚ ℂ}

/-- Integer coefficients give witnesses in exactly the same row set. -/
theorem row_of_int_finset {ι : Type*} (I : Finset ι) (z : ι → ℂ) (c : ι → ℤ)
    (hm : ∀ i ∈ I, z i ^ m = 1) (hw : (∑ i ∈ I, (c i : ℂ) * z i) ∈ W)
    (hf : ∀ J ⊆ I, J.Nonempty → (∑ i ∈ J, (c i : ℂ) * z i) ≠ 0) :
    Row m W (I.val.map z) := by
  refine row_of_finset I z (fun i => (c i : ℚ)) hm ?_ ?_
  · simpa only [Rat.smul_def,Rat.cast_intCast] using hw
  · intro J hJ hn
    simpa only [Rat.smul_def,Rat.cast_intCast] using hf J hJ hn

/-- The finite sample estimate controls the whole family. -/
theorem Bound.all_rows (h : Bound C m ρ) (W : Submodule ℚ ℂ) [Module.Finite ℚ W] (u : ℕ) :
    let A := {S : Multiset ℂ | S.card = u ∧ Row m W S}
    A.Finite ∧ (A.ncard : ℝ) ≤ C ^ (finrank ℚ W + u) * ρ ^ u := by
  intro A
  have hf : A.Finite := by
    by_contra hinf
    obtain ⟨n,hn⟩ := exists_nat_gt (C ^ (finrank ℚ W + u) * ρ ^ u)
    obtain ⟨F,hF,hc⟩ := Set.Infinite.exists_subset_card_eq (s := A) hinf n
    have hb := h W u F (fun _ hx => hF hx)
    rw [hc] at hb
    exact hn.not_ge hb
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card A hf]
  exact h W u hf.toFinset (fun _ hx => hf.mem_toFinset.mp hx)

/-- A multiset may repeat a root and use a different coefficient on
each occurrence. No independence assumption remains in the conclusion. -/
theorem IndependentBound.all_rows (h : IndependentBound C m ρ) (hC : 1 ≤ C)
    (hρ : 0 ≤ ρ) (W : Submodule ℚ ℂ) [Module.Finite ℚ W] (u : ℕ) :
    let A := {S : Multiset ℂ | S.card = u ∧ Row m W S}
    A.Finite ∧ (A.ncard : ℝ) ≤ (2*C^2) ^ (finrank ℚ W + u) * ρ ^ u :=
  (h.bound hC hρ).all_rows W u

end Unity.RowSpace
end
