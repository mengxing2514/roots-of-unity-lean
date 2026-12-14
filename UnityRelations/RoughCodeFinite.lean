module

public import UnityRelations.RoughRecords
public import UnityRelations.RoughWalk

@[expose] public section
namespace Unity.RoughCodeFinite

noncomputable section

instance packetFinite (X A : Type*) [Fintype X] [Fintype A] (N : ℕ) :
    Finite (RoughRecords.Packet X A N) := by
  unfold RoughRecords.Packet
  infer_instance

instance wordFinite (A : Type*) [Fintype A] (N : ℕ) :
    Finite {L : List A // L.length ≤ N} := by
  let f : {L : List A // L.length ≤ N} → (Fin N → Option A) := fun L i => L.val[i.val]?
  apply Finite.of_injective f
  intro L K h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < N
  · exact congrFun h ⟨i,hi⟩
  · have hL : L.val.length ≤ i := L.property.trans (le_of_not_gt hi)
    have hK : K.val.length ≤ i := K.property.trans (le_of_not_gt hi)
    simp [List.getElem?_eq_none_iff.mpr hL,List.getElem?_eq_none_iff.mpr hK]

end
end Unity.RoughCodeFinite
