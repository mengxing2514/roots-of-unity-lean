import UniformCount.FibreEntropy

/-! Restricting the fibre estimate to the uncut coordinates and restoring
the other entries at a cost of at most one bit per entry. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {Ω ι : Type}

theorem bag_coe_sort (k : Finset ι) (v : ι → ℂ) :
    bag (Finset.univ : Finset k) (fun i => v i) = bag k v := by
  rw [bag, bag, Finset.univ_eq_attach, Finset.attach_val]
  change Multiset.map (v ∘ Subtype.val) k.val.attach = k.val.map v
  rw [← Multiset.map_map, Multiset.attach_map_val]

/-- Estimate (C) for a selected subset of the coordinates. -/
theorem fibre_entropy_bound_on (s : Finset Ω) (hs : s.Nonempty) (k : Finset ι)
    (u : Ω → ι → Bool) (v : ι → ℂ)
    (hfix : ∀ w ∈ s, ∀ z ∈ s, (∑ i ∈ k, if u w i then v i else 0) =
      ∑ i ∈ k, if u z i then v i else 0) :
    entropyScore.H (bag k v) ≤ 3 * ((k.card : ℝ) - ent s (Fibre.observe k u)) := by
  have h := fibre_entropy_bound s hs (Fibre.observe k u) (fun i : k => v i) (by
    intro w hw z hz
    exact (Finset.sum_coe_sort k (fun i => if u w i then v i else 0)).trans
      ((hfix w hw z hz).trans (Finset.sum_coe_sort k (fun i => if u z i then v i else 0)).symm))
  rw [bag_coe_sort, Fintype.card_coe] at h
  exact h

theorem BitScore.add_le_card (F : BitScore) (A B : Multiset ℂ) :
    F.H (A + B) ≤ F.H A + B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    rw [Multiset.add_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, F.step x (A + B)]

/-- The other coordinates contribute at most one bit each. -/
theorem fibre_entropy_with_extras (s : Finset Ω) (hs : s.Nonempty) {k l : Finset ι}
    (hkl : k ⊆ l) (u : Ω → ι → Bool) (v : ι → ℂ)
    (hfix : ∀ w ∈ s, ∀ z ∈ s, (∑ i ∈ k, if u w i then v i else 0) =
      ∑ i ∈ k, if u z i then v i else 0) :
    entropyScore.H (bag l v) ≤
      3 * ((k.card : ℝ) - ent s (Fibre.observe k u)) + ((l.card : ℝ) - k.card) := by
  have hle : bag k v ≤ bag l v := Multiset.map_le_map (Finset.val_le_iff.mpr hkl)
  obtain ⟨B, hB⟩ := Multiset.le_iff_exists_add.mp hle
  have hc := congrArg Multiset.card hB
  simp only [bag, Multiset.card_add, Multiset.card_map, Finset.card_val] at hc
  have hc' : (l.card : ℝ) = k.card + (B.card : ℝ) := by exact_mod_cast hc
  rw [hB]
  linarith only [hc', entropyScore.add_le_card (bag k v) B, fibre_entropy_bound_on s hs k u v hfix]

end
end UniformCount
