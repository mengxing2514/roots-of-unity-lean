module

public import UnityRelations.MarkedRows
public import UnityRelations.MarkedCounting

@[expose] public section

/-! A common encoding for the ordinary and additional choices of rows. -/
noncomputable section
namespace Unity.Marked

open Unity.Words Unity.CyclotomicSlice Polynomial
open scoped Classical

variable {n d : ℕ} {β a b : ℂ} {c c' : Config d}

/-- Data before one root is deleted in the first row. -/
structure Valid (n : ℕ) (β : ℂ) (c : Config d) : Prop where
  head : OnRoots n c.1.1 ∧ Free c.1.1 ∧ c.1.1.sum = β ∧ c.1.1.Nodup
  mark : c.1.2 ∈ c.1.1
  tail : ∀ i, OnRoots n (c.2 i) ∧ Free (c.2 i) ∧ (c.2 i).sum = β ∧ (c.2 i).Nodup

theorem valid_choices {A : Finset (Multiset ℂ)}
    (hA : ∀ s ∈ A, OnRoots n s ∧ Free s ∧ s.sum = β ∧ s.Nodup)
    (h : c ∈ choices A A d) : Valid n β c := by
  obtain ⟨⟨hs, hu⟩, ht⟩ := mem_choices.mp h
  exact ⟨hA _ hs, hu, fun i => hA _ (ht i)⟩

theorem ne_of_pow (hn : 0 < n) (h : a ^ n = 1) : a ≠ 0 :=
  RootColour.IsRoot.ne_zero ⟨n, hn, h⟩

theorem normSq_of_pow (hn : 0 < n) (h : a ^ n = 1) : Complex.normSq a = 1 := by
  apply (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg a) hn.ne').mp
  rw [← map_pow, h, map_one]

theorem Valid.mark_pow (v : Valid n β c) : c.1.2 ^ n = 1 :=
  v.head.1 _ v.mark

theorem Valid.mark_ne (v : Valid n β c) (hn : 0 < n) : c.1.2 ≠ 0 :=
  ne_of_pow hn v.mark_pow

theorem Valid.sum_mem (v : Valid n β c) (hn : 0 < n) : β ∈ B n := by
  rw [← v.head.2.2.1]
  exact (B n).multiset_sum_mem _ fun z hz => mem_B hn ⟨z, v.head.1 z hz⟩

def arrangement (c : Config d) (b a : ℂ) : Fin (d + 1) → Multiset ℂ :=
  withHead (scale b (c.1.1.erase c.1.2)) fun j => scale a (c.2 j)

def encode (D : Frame n d) (c : Config d) (b a : ℂ) : Multiset ℂ :=
  joinRows D.S (arrangement c b a)

theorem arrangement_on (v : Valid n β c) (hb : b ^ n = 1) (ha : a ^ n = 1) :
    ∀ i, OnRoots n (arrangement c b a i) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · exact scale_on hb (on_sub v.head.1 (Multiset.erase_le _ _))
  · intro j
    rw [arrangement, withHead_succ]
    exact scale_on ha (v.tail j).1

theorem arrangement_free (v : Valid n β c) (hb : b ≠ 0) (ha : a ≠ 0) :
    ∀ i, Free (arrangement c b a i) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · exact scale_free hb (free_sub v.head.2.1 (Multiset.erase_le _ _))
  · intro j
    rw [arrangement, withHead_succ]
    exact scale_free ha (v.tail j).2.1

theorem arrangement_nodup (v : Valid n β c) (hb : b ≠ 0) (ha : a ≠ 0) :
    ∀ i, (arrangement c b a i).Nodup := by
  intro i
  refine Fin.cases ?_ ?_ i
  · exact scale_nodup hb (v.head.2.2.2.erase _)
  · intro j
    rw [arrangement, withHead_succ]
    exact scale_nodup ha (v.tail j).2.2.2

theorem encode_card (D : Frame n d) (v : Valid n β c) (b a : ℂ) :
    (encode D c b a).card = c.1.1.card - 1 + ∑ i, (c.2 i).card := by
  rw [encode, joinRows_card, Fin.sum_univ_succ]
  simp only [arrangement, withHead_zero, withHead_succ, scale, Multiset.card_map,
    Multiset.card_erase_of_mem v.mark, Nat.pred_eq_sub_one]

theorem encode_signature (D : Frame n d) (v : Valid n β c) (hb : b ^ n = 1)
    (ha : a ^ n = 1) : signature D (encode D c b a) = a * β := by
  rw [signature, encode, rows_joinRows D.S (arrangement_on v hb ha),
    arrangement, withHead_succ, scale_sum, (v.tail D.j).2.2.1]

/-- A row test for the two scalings: no nonzero subsum can be common
to the surviving first row and all the other rows. -/
def Cut (c : Config d) (b a : ℂ) : Prop :=
  ∀ r ≤ c.1.1.erase c.1.2, ∀ t : Fin d → Multiset ℂ, (∀ j, t j ≤ c.2 j) →
    (∀ j, b * r.sum = a * (t j).sum) → r.sum = 0

theorem encode_good (D : Frame n d) (v : Valid n β c)
    (hb : b ^ n = 1) (ha : a ^ n = 1)
    (hbalance : b * (β - c.1.2) = 1 + a * β) (hcut : Cut c b a) :
    OnRoots (n * (d + 1)) (encode D c b a) ∧ Free (encode D c b a) ∧
    (encode D c b a).sum = 1 ∧ (encode D c b a).Nodup := by
  have hb0 := ne_of_pow D.pos hb
  have ha0 := ne_of_pow D.pos ha
  have hon := arrangement_on v hb ha
  refine ⟨joinRows_on D.S hon, join_free D hon (arrangement_free v hb0 ha0) ?_,
    join_one D _ ((B n).mul_mem (mem_B D.pos ⟨a, ha⟩) (v.sum_mem D.pos)) ?_ ?_,
    join_nodup D hon (arrangement_nodup v hb0 ha0)⟩
  · intro t ht heq
    have hrest := scale_le hb0 (show t 0 ≤ scale b (c.1.1.erase c.1.2) from ht 0)
    have hother (j : Fin d) : scale a⁻¹ (t j.succ) ≤ c.2 j := by
      apply scale_le ha0
      simpa only [arrangement, withHead_succ] using ht j.succ
    have hz := hcut _ hrest _ hother (fun j => by
      rw [scale_sum, scale_sum, mul_inv_cancel_left₀ hb0, mul_inv_cancel_left₀ ha0, heq 0 j.succ])
    rw [scale_sum] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hb0)
  · have hs := Multiset.sum_erase v.mark
    rw [v.head.2.2.1] at hs
    have he : (c.1.1.erase c.1.2).sum = β - c.1.2 :=
      eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hs)
    rw [arrangement, withHead_zero, scale_sum, he, hbalance]
  · intro j
    rw [arrangement, withHead_succ, scale_sum, (v.tail j).2.2.1]

/-- Once the marked root is determined by a nonzero row, all rows
and the original first word are determined. -/
theorem encode_recover (D : Frame n d) (v : Valid n β c) (v' : Valid n β c')
    (hb : b ^ n = 1) (ha : a ^ n = 1) (hmark : c.1.2 = c'.1.2)
    (he : encode D c b a = encode D c' b a) : c = c' := by
  have hr := congrArg (rows D.S) he
  rw [encode, encode, rows_joinRows D.S (arrangement_on v hb ha),
    rows_joinRows D.S (arrangement_on v' hb ha)] at hr
  have h0 := congrFun hr 0
  simp only [arrangement, withHead_zero] at h0
  have herase := scale_inj (ne_of_pow D.pos hb) h0
  have hfirst : c.1.1 = c'.1.1 := by
    calc
      _ = c.1.2 ::ₘ c.1.1.erase c.1.2 := (Multiset.cons_erase v.mark).symm
      _ = c'.1.2 ::ₘ c'.1.1.erase c'.1.2 := by rw [herase, hmark]
      _ = _ := Multiset.cons_erase v'.mark
  refine Prod.ext (Sigma.ext hfirst (heq_of_eq hmark)) ?_
  funext j
  have hj := congrFun hr j.succ
  simp only [arrangement, withHead_succ] at hj
  exact scale_inj (ne_of_pow D.pos ha) hj

theorem weight_image {A : Finset (Config d)} {f : Config d → Multiset ℂ}
    (hinj : Set.InjOn f A)
    (hcard : ∀ c ∈ A, (f c).card = c.1.1.card - 1 + ∑ i, (c.2 i).card) :
    weight (A.image f) = ∑ c ∈ A, score c := by
  rw [weight, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun c hc => by rw [hcard c hc, score]

end Unity.Marked
end
