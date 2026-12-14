module

public import UnityRelations.RoughConnectedRank
public import UnityRelations.RoughConnectedCuts

/-! Projection of a connected set to any coprime group of prime factors. -/

@[expose] public section
noncomputable section

namespace Unity.RoughConnected
open Finset
open scoped Classical

variable {n d : ℕ} {S : Finset ℂ}

/-- The preimage of a cut in the projected set would be a vanishing
partial sum of the original relation. -/
theorem Connected.image_proj (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hz : ∀ z ∈ S, z ^ (n * d) = 1) (hS : Connected S) :
    Connected (S.image (proj n d)) := by
  have hne := hS.1.image (proj n d)
  rcases hS.2 with h1 | ⟨b, _, hb, hm⟩
  · refine ⟨hne, Or.inl ?_⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    rw [image_singleton, card_singleton]
  apply connected_of_noCut hne
  intro T ht hnt L hL
  let U := S.filter fun z => proj n d z ∈ T
  have hnu : U.Nonempty := by
    obtain ⟨x, hx⟩ := hnt
    obtain ⟨z, hz', rfl⟩ := mem_image.mp (ht hx)
    exact ⟨z, mem_filter.mpr ⟨hz', hx⟩⟩
  have he := tensor_sum hn hd hc (x := fun i : S => proj n d i.val)
    (y := fun i : S => proj d n i.val) (fun i => proj_pow hc (hz i.val i.property))
    (fun i => proj_pow_right hc (hz i.val i.property)) (fun i => b i.val)
    (connected_sum hc hz hb) L
  have hu : U = S := by
    by_contra hne'
    apply hm U (filter_subset _ _) hnu hne'
    unfold U
    rw [sum_filter, ← sum_coe_sort S (fun z => if proj n d z ∈ T then (b z : ℂ) * z else 0)]
    apply Eq.trans _ he
    apply Finset.sum_congr rfl
    intro i _
    rw [hL _ (mem_image_of_mem _ i.property)]
    by_cases hi : proj n d i.val ∈ T
    · simp only [hi, ↓reduceIte, proj_mul_proj hc (hz i.val i.property)]
    · simp only [hi, ↓reduceIte, zero_mul, mul_zero]
  apply Finset.Subset.antisymm ht
  intro x hx
  obtain ⟨z, hz', rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (show z ∈ U from hu.symm ▸ hz')).2

theorem Connected.image_proj_right (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hz : ∀ z ∈ S, z ^ (n * d) = 1) (hS : Connected S) :
    Connected (S.image (proj d n)) :=
  hS.image_proj hd hn hc.symm (by simpa only [Nat.mul_comm d n] using hz)

end Unity.RoughConnected
