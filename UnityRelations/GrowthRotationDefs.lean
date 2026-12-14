module

public import UnityRelations.WordDefs

@[expose] public section

namespace Unity.Growth

open Unity.RootColour Unity.Words


/-- A nonempty minimal vanishing multiset of complex roots of unity. -/
def Minimal (s : Multiset ℂ) : Prop :=
  s ≠ 0 ∧ (∀ z ∈ s, IsRoot z) ∧ s.sum = 0 ∧
    ∀ t ≤ s, t ≠ 0 → t.sum = 0 → t = s

/-- Distinguish one term of a minimal sum and remove it. -/
theorem minimal_cons_iff (a : ℂ) (s : Multiset ℂ) :
    Minimal (a ::ₘ s) ↔ IsRoot a ∧ (∀ z ∈ s, IsRoot z) ∧ s.sum = -a ∧ Free s := by
  constructor
  · rintro ⟨_, hr, hs, hm⟩
    refine ⟨hr _ (Multiset.mem_cons_self _ _), fun z hz => hr _ (Multiset.mem_cons_of_mem hz),
      ?_, ?_⟩
    · rw [Multiset.sum_cons] at hs
      exact eq_neg_of_add_eq_zero_right hs
    · intro t ht ht0 hsum
      have he := hm t (ht.trans (Multiset.le_cons_self s a)) ht0 hsum
      have hc := Multiset.card_le_card ht
      rw [he, Multiset.card_cons] at hc
      exact Nat.not_succ_le_self _ hc
  · rintro ⟨ha, hr, hs, hf⟩
    refine ⟨Multiset.cons_ne_zero, ?_, by simp [hs], ?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact hr z hz
    · intro t ht ht0 hsum
      by_cases hmem : a ∈ t
      · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hmem
        have hu := (Multiset.cons_le_cons_iff a).mp ht
        obtain ⟨v, hv⟩ := exists_add_of_le hu
        have hsub : v ≤ s := by rw [hv]; exact le_add_self
        rw [Multiset.sum_cons] at hsum
        have hv0 : v.sum = 0 := by
          rw [hv, Multiset.sum_add, eq_neg_of_add_eq_zero_right hsum] at hs
          exact add_left_cancel (hs.trans (add_zero _).symm)
        have he : v = 0 := Classical.byContradiction fun h => hf _ hsub h hv0
        rw [hv, he, add_zero]
      · exact (hf t ((Multiset.le_cons_of_notMem hmem).mp ht) ht0 hsum).elim

theorem minimal_iff (s : Multiset ℂ) :
    Minimal (1 ::ₘ s) ↔ (∀ z ∈ s, IsRoot z) ∧ s.sum = -1 ∧ Free s := by
  have h : IsRoot 1 := ⟨1, Nat.one_pos, one_pow _⟩
  rw [minimal_cons_iff, and_iff_right h]

end Unity.Growth
