module

public import UnityRelations.HeightEdgesBasic

@[expose] public section

/-! Rotate each edge incident with v by the inverse of v.
This preserves its cardinality and all its zero subsums. -/
noncomputable section
namespace Unity.HeightEdges
open Finset
open scoped Classical

def incident (m y j : ℕ) (v : ℂ) : Finset (Finset ℂ) :=
  (roots m).powerset.filter fun S => Edge m y S ∧ v ∈ S ∧ S.card = j

variable {m y j : ℕ} {v : ℂ} {S : Finset ℂ}

theorem mem_incident (hm : 0 < m) :
    S ∈ incident m y j v ↔ Edge m y S ∧ v ∈ S ∧ S.card = j := by
  rw [incident,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1.subset hm,h⟩⟩

theorem incident_set (hm : 0 < m) (y j : ℕ) (v : ℂ) :
    {S : Finset ℂ | S ∈ {S | Edge m y S} ∧ v ∈ S ∧ S.card = j} =
      (incident m y j v : Set (Finset ℂ)) := by
  ext S
  exact (mem_incident hm).symm

theorem Edge.rotate (h : Edge m y S) (hv : v ∈ S) (hm : 0 < m) :
    Edge m y (S.image (fun z => v⁻¹ * z)) := by
  obtain ⟨hne,hr,b,hb,hz,hmin⟩ := h
  have hv₀ := (show RootColour.IsRoot v from ⟨m,hm,hr v hv⟩).ne_zero
  have hinj := mul_right_injective₀ (inv_ne_zero hv₀)
  let c (x : ℂ) := b (v * x)
  have hc (z : ℂ) : c (v⁻¹ * z) = b z := by simp [c,hv₀]
  have hsum (A : Finset ℂ) :
      (∑ x ∈ A.image (fun z => v⁻¹ * z), (c x : ℂ) * x) =
        v⁻¹ * (∑ x ∈ A, (b x : ℂ) * x) := by
    rw [sum_image hinj.injOn,mul_sum]
    exact sum_congr rfl fun z _ => by rw [hc,mul_left_comm]
  refine ⟨hne.image _,?_,c,?_,by rw [hsum,hz,mul_zero],?_⟩
  · intro x hx
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    rw [mul_pow,inv_pow,hr v hv,hr z hz',inv_one,mul_one]
  · intro x hx
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    rw [hc]
    exact hb z hz'
  · intro T hT htne ht
    obtain ⟨A,ha,rfl⟩ := subset_image_iff.mp hT
    rw [hsum]
    exact mul_ne_zero (inv_ne_zero hv₀)
      (hmin A ha (image_nonempty.mp htne) (fun he => ht (congrArg (Finset.image (fun z => v⁻¹ * z)) he)))

theorem incident_le_one (hm : 0 < m) (y j : ℕ) (v : ℂ) :
    (incident m y j v).card ≤ (incident m y j 1).card := by
  rcases (incident m y j v).eq_empty_or_nonempty with he | ⟨S,hS⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  obtain ⟨h,hv,_⟩ := (mem_incident hm).mp hS
  have hv₀ := (show RootColour.IsRoot v from ⟨m,hm,h.2.1 v hv⟩).ne_zero
  have hinj := mul_right_injective₀ (inv_ne_zero hv₀)
  refine card_le_card_of_injOn (Finset.image (fun z => v⁻¹ * z)) ?_
    (Finset.image_injective hinj).injOn
  intro T hT
  obtain ⟨ht,hv',hc⟩ := (mem_incident hm).mp hT
  exact (mem_incident hm).mpr ⟨ht.rotate hv' hm,
    mem_image.mpr ⟨v,hv',inv_mul_cancel₀ hv₀⟩,(card_image_of_injective T hinj).trans hc⟩

end Unity.HeightEdges
end
