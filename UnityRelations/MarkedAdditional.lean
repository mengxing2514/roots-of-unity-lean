module

public import UnityRelations.MarkedEncode

@[expose] public section

/-! Extra words made from seven rows of a common sum. -/
noncomputable section
namespace Unity.Marked

open Unity.Words Polynomial
open scoped Classical

variable {n : ℕ} {E : Extra n} {c : Config 6}

theorem extra_valid (h : c ∈ extraChoices E) : Valid n E.β c :=
  valid_choices E.good (mem_extra.mp h).1

theorem extra_nonzero (E : Extra n) : E.β ≠ 0 := by
  obtain ⟨_, hf, hs, _⟩ := E.good _ E.pair_mem
  have hne : E.pair ≠ 0 := by
    obtain ⟨z, hz⟩ := E.pair_shape
    simp [hz]
  rw [← hs]
  exact hf E.pair le_rfl hne

private theorem pair_sums {s : Multiset ℂ} {z : ℂ} (h : s ≤ {1, z}) :
    s.sum = 0 ∨ s.sum = 1 ∨ s.sum = z ∨ s.sum = 1 + z := by
  change s ≤ 1 ::ₘ {z} at h
  by_cases h1 : 1 ∈ s
  · have ht := Multiset.erase_le_iff_le_cons.mpr h
    rw [← Multiset.sum_erase h1]
    rcases Multiset.le_singleton.mp ht with ht | ht <;> simp [ht]
  · rcases Multiset.le_singleton.mp ((Multiset.le_cons_of_notMem h1).mp h) with ht | ht <;>
      simp [ht]

theorem proper_sum_ne {s t : Multiset ℂ} (hf : Free s) (ht : t < s) :
    t.sum ≠ s.sum := by
  intro he
  obtain ⟨v, hv⟩ := Multiset.le_iff_exists_add.mp ht.le
  have hne : v ≠ 0 := by
    intro h
    rw [h, add_zero] at hv
    exact ht.ne hv.symm
  apply hf v (by rw [hv]; exact Multiset.le_add_left _ _) hne
  rw [hv, Multiset.sum_add] at he
  exact add_left_cancel ((add_zero t.sum).trans he) |>.symm

/-- A row without a subsum one also has no subsum equal to its total minus one. -/
private theorem avoid_pair {s t : Multiset ℂ} {z : ℂ} (hs : s.sum = 1 + z)
    (hbad : ¬ hasOne s) (ht : t ≤ s) : t.sum ≠ 1 ∧ t.sum ≠ z := by
  refine ⟨fun h => hbad ⟨t, ht, h⟩, ?_⟩
  intro he
  apply hbad
  refine ⟨s - t, Multiset.sub_le_self _ _, ?_⟩
  apply add_right_cancel (b := t.sum)
  rw [← Multiset.sum_add, Multiset.sub_add_cancel ht, he, hs]

theorem extra_cut (hn : 0 < n) (h : c ∈ extraChoices E) :
    Cut c (-c.1.2⁻¹) (-c.1.2⁻¹) := by
  have v := extra_valid h
  obtain ⟨_, hp, hb⟩ := mem_extra.mp h
  obtain ⟨z, hz⟩ := E.pair_shape
  have hβ : E.β = 1 + z := by
    rw [← (E.good _ E.pair_mem).2.2.1, hz]
    simp
  intro r hr t ht he
  have hr' : r < c.1.1 := lt_of_le_of_lt hr (Multiset.erase_lt.mpr v.mark)
  have heq (i) : r.sum = (t i).sum :=
    mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (v.mark_ne hn))) (he i)
  have hm : r.sum = 0 ∨ r.sum = 1 ∨ r.sum = z ∨ r.sum = 1 + z := by
    rcases hp with hp | ⟨i, hi⟩
    · exact pair_sums (hr'.le.trans (hp.trans hz).le)
    · rw [heq i]
      exact pair_sums ((ht i).trans (hi.trans hz).le)
  have havoid : r.sum ≠ 1 ∧ r.sum ≠ z := by
    rcases hb with hb | ⟨i, hi⟩
    · exact avoid_pair (v.head.2.2.1.trans hβ) hb hr'.le
    · rw [heq i]
      exact avoid_pair ((v.tail i).2.2.1.trans hβ) hi (ht i)
  rcases hm with hm | hm | hm | hm
  · exact hm
  · exact (havoid.1 hm).elim
  · exact (havoid.2 hm).elim
  · exact (proper_sum_ne v.head.2.1 hr' (hm.trans (v.head.2.2.1.trans hβ).symm)).elim

def extraWord (D : Frame n 6) (c : Config 6) : Multiset ℂ :=
  encode D c (-c.1.2⁻¹) (-c.1.2⁻¹)

def extraWords (D : Frame n 6) (E : Extra n) : Finset (Multiset ℂ) :=
  (extraChoices E).image (extraWord D)

theorem extra_pow (D : Frame n 6) (h : c ∈ extraChoices E) :
    (-c.1.2⁻¹) ^ n = 1 := by
  rw [D.even.neg_pow, inv_pow, (extra_valid h).mark_pow, inv_one]

theorem extra_good (D : Frame n 6) (h : c ∈ extraChoices E) :
    OnRoots (n * 7) (extraWord D c) ∧ Free (extraWord D c) ∧
      (extraWord D c).sum = 1 ∧ (extraWord D c).Nodup := by
  have v := extra_valid h
  refine encode_good D v (extra_pow D h) (extra_pow D h) ?_ (extra_cut D.pos h)
  rw [mul_sub, neg_mul _ c.1.2, inv_mul_cancel₀ (v.mark_ne D.pos), sub_neg_eq_add, add_comm]

theorem extra_signature (D : Frame n 6) (h : c ∈ extraChoices E) :
    signature D (extraWord D c) = -c.1.2⁻¹ * E.β :=
  encode_signature D (extra_valid h) (extra_pow D h) (extra_pow D h)

theorem extra_inj (D : Frame n 6) (E : Extra n) :
    Set.InjOn (extraWord D) (extraChoices E) := by
  intro c hc c' hc' he
  have h := congrArg (signature D) he
  rw [extra_signature D hc, extra_signature D hc'] at h
  have hu : c.1.2 = c'.1.2 :=
    inv_injective (neg_injective (mul_right_cancel₀ (extra_nonzero E) h))
  apply encode_recover D (extra_valid hc) (extra_valid hc') (extra_pow D hc) (extra_pow D hc) hu
  simpa only [extraWord, hu] using he

theorem extra_normSq (D : Frame n 6) {s : Multiset ℂ} (h : s ∈ extraWords D E) :
    Complex.normSq (signature D s) = Complex.normSq E.β := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
  rw [extra_signature D hc, Complex.normSq_mul, normSq_of_pow D.pos (extra_pow D hc), one_mul]

theorem weight_extraWords (D : Frame n 6) (E : Extra n) :
    weight (extraWords D E) = bonus (weight E.words) (weight (blocked E.words)) := by
  exact (weight_image (extra_inj D E)
    (fun c hc => encode_card D (extra_valid hc) _ _)).trans (sum_extra E)

end Unity.Marked
end
