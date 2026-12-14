module

public import UnityRelations.LeafBookDefs
public import UnityRelations.MiddleScanPair

/-! Linear information on registers of signed root occurrences. -/

@[expose] public section

noncomputable section
namespace Unity.LeafBook
open Finset Unity.MiddleScan
open scoped Classical

variable {α : Type} {s : Finset α} {U : Book α} {L M : α → Row}

namespace KnownRow

theorem congr (h : KnownRow s U L) (he : ∀ w ∈ s, L w = M w) : KnownRow s U M := by
  obtain ⟨T,hT,hL⟩ := h
  exact ⟨T,hT,fun w hw => (hL w hw).trans (he w hw)⟩

theorem zero (s : Finset α) (U : Book α) : KnownRow s U (fun _ => 0) :=
  ⟨0,by simp,by simp⟩

theorem singleton (z : Entry α) (hz : Known s U (fun w => (z.2 w : ℂ))) :
    KnownRow s U (fun w => {atSample w z}) := by
  refine ⟨{z},?_,by simp⟩
  intro u hu
  rw [Multiset.mem_singleton.mp hu]
  exact hz

theorem add (hL : KnownRow s U L) (hM : KnownRow s U M) :
    KnownRow s U (fun w => L w + M w) := by
  obtain ⟨T,hT,he⟩ := hL
  obtain ⟨V,hV,hf⟩ := hM
  refine ⟨T+V,?_,fun w hw => by rw [Multiset.map_add,he w hw,hf w hw]⟩
  intro z hz
  exact (Multiset.mem_add.mp hz).elim (hT z) (hV z)

theorem sum {ι : Type} (T : Finset ι) (f : ι → α → Row)
    (h : ∀ i ∈ T, KnownRow s U (f i)) :
    KnownRow s U (fun w => ∑ i ∈ T, f i w) := by
  induction T using Finset.induction_on with
  | empty => simpa using zero s U
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem digit (h : KnownRow s U L) (u : ℂ) :
    KnownRow s U (fun w => (L w).map (MiddleScan.digit u)) := by
  obtain ⟨T,hT,he⟩ := h
  refine ⟨T.map (fun z => (u*z.1,z.2)),?_,?_⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hz
    exact hT v hv
  · intro w hw
    change _ = (L w).map (MiddleScan.digit u)
    rw [← he w hw,Multiset.map_map,Multiset.map_map]
    rfl

theorem restore {p : ℕ} (u : Fin p → ℂ) (X : α → Fin p → Row)
    (h : ∀ i, KnownRow s U (fun w => X w i)) :
    KnownRow s U (fun w => MiddleScan.restore u (X w)) :=
  sum univ (fun i w => (X w i).map (MiddleScan.digit (u i))) (fun i _ => (h i).digit (u i))

/-- The coefficients may depend on the sample. The multiset of roots is fixed. -/
theorem roots (h : KnownRow s U L) :
    ∃ P : Multiset ℂ, ∀ w ∈ s, (L w).map Prod.fst = P := by
  obtain ⟨T,_,he⟩ := h
  refine ⟨T.map Prod.fst,fun w hw => ?_⟩
  rw [← he w hw,Multiset.map_map]
  rfl

theorem card_eq (h : KnownRow s U L) {w v : α} (hw : w ∈ s) (hv : v ∈ s) :
    (L w).card = (L v).card := by
  obtain ⟨T,_,he⟩ := h
  rw [← he w hw,← he v hv,Multiset.card_map,Multiset.card_map]

private theorem value_register (T : Register α)
    (hT : ∀ z ∈ T, Known s U (fun w => (z.2 w : ℂ))) :
    Known s U (fun w => MiddleScan.value (T.map (atSample w))) := by
  induction T using Multiset.induction_on with
  | empty => simpa using Known.zero s U
  | @cons z T ih =>
    have hz := (hT z (Multiset.mem_cons_self ..)).mul z.1
    have hr := ih (fun u hu => hT u (Multiset.mem_cons_of_mem hu))
    have he (w : α) : MiddleScan.value ((z ::ₘ T).map (atSample w)) =
        z.1 * (z.2 w : ℂ) + MiddleScan.value (T.map (atSample w)) := by
      rw [Multiset.map_cons,← Multiset.singleton_add,value_add]
      simp [MiddleScan.value,atSample,mul_comm]
    simp_rw [he]
    exact hz.add hr

theorem value (h : KnownRow s U L) : Known s U (fun w => MiddleScan.value (L w)) := by
  obtain ⟨T,hT,he⟩ := h
  obtain ⟨b,hb⟩ := value_register T hT
  exact ⟨b,fun w hw => (hb w hw).trans (congrArg MiddleScan.value (he w hw))⟩

end KnownRow
end Unity.LeafBook
end
