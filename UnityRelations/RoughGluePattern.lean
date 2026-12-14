module

public import UnityRelations.RoughGlueForms

/-!
# Encoding the support in an independent rectangle

A basis of the vanishing forms determines the entire zero pattern.
Only its positions are needed.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughGlue
open Unity.RoughConnected Finset Module Submodule
open scoped Classical

variable {P Q S : Finset ℂ}

theorem zero_pattern (P Q : Finset ℂ) (L : (Q → ℚ) →ₗ[ℚ] ℚ) :
    ∃ H : Finset ℂ, H ⊆ P ∧ H.card ≤ Q.card ∧
      ∀ x ∈ P, form P Q x ∈ span ℚ (form P Q '' (H : Set ℂ)) ↔ L (form P Q x) = 0 := by
  let T : Set ℂ := {x | x ∈ P ∧ L (form P Q x) = 0}
  obtain ⟨A, ha, _, hspan, hind⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℚ (form P Q)) (Set.empty_subset T)
  have hsub : A ⊆ (P : Set ℂ) := fun a h => (ha h).1
  have hfin : A.Finite := P.finite_toSet.subset hsub
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact fun _ h => hsub (hfin.mem_toFinset.mp h)
  · have hli : LinearIndepOn ℚ (form P Q) (hfin.toFinset : Set ℂ) := by
      rwa [hfin.coe_toFinset]
    simpa only [finrank_pi, Fintype.card_coe] using
      (show LinearIndependent ℚ (fun a : hfin.toFinset => form P Q a.val) from hli).fintype_card_le_finrank
  · rw [hfin.coe_toFinset]
    intro x hx
    constructor
    · have hker : span ℚ (form P Q '' A) ≤ LinearMap.ker L := by
        apply span_le.mpr
        rintro _ ⟨y, hy, rfl⟩
        exact (ha hy).2
      exact fun h => hker h
    · exact fun he => hspan ⟨x, ⟨hx, he⟩, rfl⟩

def recover (P Q H : Finset ℂ) : Finset ℂ :=
  Q ∪ P.filter fun x => form P Q x ∉ span ℚ (form P Q '' (H : Set ℂ))

theorem exists_recover (hi : LinearIndepOn ℚ id (P : Set ℂ)) (hq : Q = S \ P)
    (hs : Connected S) (hs2 : 2 ≤ S.card) :
    ∃ H : Finset ℂ, H ⊆ P ∧ H.card ≤ Q.card ∧ recover P Q H = S := by
  obtain ⟨b, hb, hr, _⟩ := hs.2.resolve_left (by omega)
  obtain ⟨H, hH, hcard, hh⟩ := zero_pattern P Q (test Q b)
  refine ⟨H, hH, hcard, ?_⟩
  ext x
  rw [recover, mem_union, mem_filter]
  by_cases hp : x ∈ P
  · rw [hh x hp, test_form_eq_zero_iff hi hq hb hr hp]
    simp [hq, hp]
  · simp [hq, hp]

end Unity.RoughGlue
end
