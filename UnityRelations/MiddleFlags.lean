module

public import UnityRelations.MiddleFlagsOne

/-! Fix all return flags of a child on one common family. -/

@[expose] public section

noncomputable section
namespace Unity.MiddleFlags
open Finset Unity.MiddleScan Unity.LeafBook
open scoped Classical

variable {α τ : Type} {p : ℕ} [NeZero p]

private theorem recover_on (s : Finset α) (U : Book α) (hs : s.Nonempty)
    (j : Fin p) (hj : 0 < j) (A B : α → τ → Row) (e : α → τ → Fin p)
    (he : ∀ w ∈ s, ∀ t, e w t < j)
    (hk : ∀ t, KnownRow s U (fun w => child (A w t) (B w t))) (I : Finset τ) :
    ∃ v ⊆ s, v.Nonempty ∧ ∃ e₀ : τ → Fin p,
      (∀ t ∈ I, KnownRow v U (fun w => A w t)) ∧
      (∀ t ∈ I, KnownRow v U (fun w => B w t)) ∧
      (∀ w ∈ v, ∀ t ∈ I, B w t ≠ 0 → e w t = e₀ t) ∧
      ∀ w ∈ v, Real.log s.card ≤ Real.log v.card + ∑ t ∈ I, cost j.val (A w t) (B w t) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨s,Subset.refl _,hs,fun _ => 0,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨r,hr,hrn,a,ha,hb,he₀,hcost⟩ := ih
    obtain ⟨T,hT,hm⟩ := (hk i).mono hr
    obtain ⟨v,hv,hvn,k,hA,hB,he₁,hprice⟩ := register U j hj (fun w => e w i) T r hrn
      (fun w => A w i) (fun w => B w i) (fun w hw => he w (hr hw) i) hT hm
    refine ⟨v,hv.trans hr,hvn,Function.update a i k,?_,?_,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hA
      · exact (ha t ht).mono hv
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hB
      · exact (hb t ht).mono hv
    · intro w hw t ht hne
      rcases mem_insert.mp ht with rfl | ht
      · rw [Function.update_self]
        exact he₁ w hw hne
      · have hti : t ≠ i := fun h => hi (h ▸ ht)
        rw [Function.update_of_ne hti]
        exact he₀ w (hv hw) t ht hne
    · intro w hw
      rw [sum_insert hi]
      linarith only [hcost w (hv hw),hprice w hw]

/-- Each retained sample pays for the flags of its own occurrences.
A nonempty B row also determines its source row on the retained family. -/
theorem recover [Fintype τ] (s : Finset α) (U : Book α) (hs : s.Nonempty)
    (j : Fin p) (hj : 0 < j) (A B : α → τ → Row) (e : α → τ → Fin p)
    (he : ∀ w ∈ s, ∀ t, e w t < j)
    (hk : ∀ t, KnownRow s U (fun w => child (A w t) (B w t))) :
    ∃ v ⊆ s, v.Nonempty ∧ ∃ e₀ : τ → Fin p,
      (∀ t, KnownRow v U (fun w => A w t)) ∧
      (∀ t, KnownRow v U (fun w => B w t)) ∧
      (∀ w ∈ v, ∀ t, B w t ≠ 0 → e w t = e₀ t) ∧
      ∀ w ∈ v, Real.log s.card ≤ Real.log v.card +
        2 * (((2 : ℝ)⁻¹)^j.val * (∑ t, ((A w t).card : ℝ)) +
            (j.val : ℝ) * (∑ t, ((B w t).card : ℝ))) := by
  obtain ⟨v,hv,hvn,e₀,ha,hb,he₀,hcost⟩ := recover_on s U hs j hj A B e he hk univ
  refine ⟨v,hv,hvn,e₀,fun t => ha t (mem_univ _),fun t => hb t (mem_univ _),
    fun w hw t => he₀ w hw t (mem_univ _),?_⟩
  intro w hw
  simpa only [cost,← mul_sum,sum_add_distrib] using hcost w hw

end Unity.MiddleFlags
end
