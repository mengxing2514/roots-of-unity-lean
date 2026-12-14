module

public import UnityRelations.WordDefs

@[expose] public section

namespace Unity.Words

open Unity.RootColour
open scoped Classical

private theorem sum_neg_word (w : Multiset ℂ) :
    (w.map Neg.neg).sum = -w.sum := by
  simpa using (Multiset.sum_map_neg (m := w) (f := id))

/-- Choose a shortest submultiset of the prescribed sum. A nonempty zero
subsum would leave a strictly shorter choice after its removal. -/
private theorem shortest_word {x : ℂ} {w : Multiset ℂ}
    (hw : ∀ z ∈ w, IsRoot z) (hx : w.sum = x) :
    ∃ v ≤ w, v ∈ sumFibre x v.card := by
  have hex : ∃ n : ℕ, ∃ v : Multiset ℂ, v ≤ w ∧ v.sum = x ∧ v.card = n :=
    ⟨w.card, w, le_rfl, hx, rfl⟩
  obtain ⟨v, hv, hsum, hcard⟩ := Nat.find_spec hex
  refine ⟨v, hv, rfl, fun z hz => hw z (Multiset.mem_of_le hv hz), hsum, ?_⟩
  intro a ha hne hzero
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp ha
  have huw : u ≤ w := le_trans (hu ▸ Multiset.le_add_left u a : u ≤ v) hv
  have hus : u.sum = x := by
    simpa only [hu, Multiset.sum_add, hzero, zero_add] using hsum
  have hmin : Nat.find hex ≤ u.card := Nat.find_min' hex ⟨u, huw, hus, rfl⟩
  have hpos := Multiset.card_pos.mpr hne
  rw [hu, Multiset.card_add] at hcard
  omega

/-- Peel off a zero-free representation of the difference of two row sums.
The submultiset t records the terms contributed by the negated row. -/
theorem peel_word {x : ℂ} {b s : Multiset ℂ} (hb : ∀ z ∈ b, IsRoot z)
    (hs : ∀ z ∈ s, IsRoot z) (he : s.sum = x + b.sum) :
    ∃ (v t s' : Multiset ℂ), v ∈ sumFibre x v.card ∧ t ≤ v ∧
      s = (v - t) + s' ∧ s'.sum = (b - t.map Neg.neg).sum ∧
      s'.card + (b - t.map Neg.neg).card + v.card = s.card + b.card := by
  have hw : ∀ z ∈ s + b.map Neg.neg, IsRoot z := by
    intro z hz
    rcases Multiset.mem_add.mp hz with hz | hz
    · exact hs z hz
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
      exact (hb y hy).neg
  have hx : (s + b.map Neg.neg).sum = x := by
    rw [Multiset.sum_add, sum_neg_word, he, add_neg_cancel_right]
  obtain ⟨v, hv, hf⟩ := shortest_word hw hx
  let t := v - s
  have ht : t ≤ v := Multiset.sub_le_self _ _
  have htn : t ≤ b.map Neg.neg := Multiset.sub_le_iff_le_add'.mpr hv
  have htb : t.map Neg.neg ≤ b := by
    simpa [Multiset.map_map, Function.comp_def] using
      (Multiset.map_le_map (f := Neg.neg) htn)
  have hvs : v - t ≤ s := Multiset.sub_le_iff_le_add.mpr Multiset.le_add_sub
  obtain ⟨s', hs'⟩ := Multiset.le_iff_exists_add.mp hvs
  refine ⟨v, t, s', hf, ht, hs', ?_, ?_⟩
  · have hrem : (b - t.map Neg.neg).sum = b.sum + t.sum := by
      rw [← sub_neg_eq_add, eq_sub_iff_add_eq, ← sum_neg_word,
        ← Multiset.sum_add, Multiset.sub_add_cancel htb]
    apply add_left_cancel (a := (v - t).sum)
    calc
      _ = s.sum := by rw [← Multiset.sum_add, ← hs']
      _ = x + b.sum := he
      _ = (v - t).sum + t.sum + b.sum := by
        rw [← Multiset.sum_add, Multiset.sub_add_cancel ht, hf.2.2.1]
      _ = _ := by rw [add_assoc, add_comm t.sum, hrem]
  · have cv := congrArg Multiset.card (Multiset.sub_add_cancel ht)
    have cb := congrArg Multiset.card (Multiset.sub_add_cancel htb)
    have cs := congrArg Multiset.card hs'
    rw [Multiset.card_add] at cv cs
    rw [Multiset.card_add, Multiset.card_map] at cb
    omega

end Unity.Words
