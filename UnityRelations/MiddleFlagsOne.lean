module

public import UnityRelations.MiddleFlagsRows
public import UnityRelations.MiddleFlagsChoice
public import UnityRelations.MiddleRoutesChoose

/-! Recover the flags of one child register occurrence by occurrence. -/

@[expose] public section

noncomputable section
namespace Unity.MiddleFlags
open Finset Unity.MiddleScan Unity.LeafBook
open scoped Classical

variable {α : Type} {p : ℕ} [NeZero p]

private theorem attach {s : Finset α} {U : Book α} {C : α → Row}
    (z : Entry α) (hz : Known s U (fun w => (z.2 w : ℂ))) (hC : KnownRow s U C) :
    KnownRow s U (fun w => atSample w z ::ₘ C w) :=
  ((KnownRow.singleton z hz).add hC).congr (fun _ _ => Multiset.singleton_add ..)

private theorem attach_neg {s : Finset α} {U : Book α} {D : α → Row}
    (z : Entry α) (hz : Known s U (fun w => (z.2 w : ℂ))) (hD : KnownRow s U D) :
    KnownRow s U (fun w => negate (atSample w z) ::ₘ D w) := by
  let v : Entry α := (z.1,fun w => -z.2 w)
  have hv : Known s U (fun w => (v.2 w : ℂ)) := by
    simpa only [v,Int.cast_neg] using hz.neg
  exact attach v hv hD

/-- Fixing one occurrence from B identifies its row of origin, even if
the same root appears at several positions in the register. -/
theorem register (U : Book α) (j : Fin p) (hj : 0 < j) (e : α → Fin p)
    (T : Register α) (s : Finset α) (hs : s.Nonempty) (A B : α → Row)
    (he : ∀ w ∈ s, e w < j)
    (hT : ∀ z ∈ T, Known s U (fun w => (z.2 w : ℂ)))
    (hm : ∀ w ∈ s, T.map (atSample w) = child (A w) (B w)) :
    ∃ v ⊆ s, v.Nonempty ∧ ∃ k : Fin p, KnownRow v U A ∧ KnownRow v U B ∧
      (∀ w ∈ v, B w ≠ 0 → e w = k) ∧
      ∀ w ∈ v, Real.log s.card ≤ Real.log v.card + cost j.val (A w) (B w) := by
  induction T using Multiset.induction_on generalizing s A B with
  | empty =>
    have hzero (w : α) (hw : w ∈ s) : A w = 0 ∧ B w = 0 := by
      have h := congrArg Multiset.card (hm w hw)
      simp only [child,Multiset.map_zero,Multiset.card_zero,Multiset.card_add,
        Multiset.card_map] at h
      exact ⟨Multiset.card_eq_zero.mp (by omega),Multiset.card_eq_zero.mp (by omega)⟩
    refine ⟨s,Subset.refl _,hs,0,(KnownRow.zero s U).congr (fun w hw => (hzero w hw).1.symm),
      (KnownRow.zero s U).congr (fun w hw => (hzero w hw).2.symm),?_,?_⟩
    · exact fun w hw h => (h (hzero w hw).2).elim
    · intro w hw
      simp [cost,(hzero w hw).1,(hzero w hw).2]
  | @cons z T ih =>
    have hex (w : α) : ∃ (C D : Row) (d : Option (Fin j.val)), w ∈ s →
        T.map (atSample w) = child C D ∧ Label (atSample w z) (e w) (A w) (B w) C D d := by
      by_cases hw : w ∈ s
      · have h := hm w hw
        rw [Multiset.map_cons] at h
        obtain ⟨C,D,d,hcd⟩ := peel (e := e w) (n := j.val) (he w hw) h
        exact ⟨C,D,d,fun _ => hcd⟩
      · exact ⟨0,0,none,fun h => (hw h).elim⟩
    choose C D f hf using hex
    have hn := Fin.val_pos_iff.mpr hj
    obtain ⟨t,ht,htn,d,hd,hprice⟩ :=
      MiddleRoutes.choose s hs f (weight j.val) (weight_pos hn) (weight_sum hn)
    obtain ⟨v,hv,hvn,k,hC,hD,hsource,hbill⟩ := ih t htn C D
      (fun w hw => he w (ht hw))
      (fun u hu => (hT u (Multiset.mem_cons_of_mem hu)).mono ht)
      (fun w hw => (hf w (ht hw)).1)
    have hvs := hv.trans ht
    have hz := (hT z (Multiset.mem_cons_self ..)).mono hvs
    have hlabel (w : α) (hw : w ∈ v) :
        Label (atSample w z) (e w) (A w) (B w) (C w) (D w) d :=
      (hd w (hv hw)) ▸ (hf w (hvs hw)).2
    have htotal (w : α) (hw : w ∈ v) :
        Real.log s.card ≤ Real.log v.card + cost j.val (A w) (B w) := by
      linarith only [hprice,hbill w hw,(hlabel w hw).cost_le hn]
    refine ⟨v,hvs,hvn,?_⟩
    cases d with
    | none =>
      exact ⟨k,(attach z hz hC).congr (fun w hw => (hlabel w hw).1.symm),
        hD.congr (fun w hw => (hlabel w hw).2.symm),
        fun w hw hne => hsource w hw (by rw [← (hlabel w hw).2]; exact hne),htotal⟩
    | some i =>
      exact ⟨⟨i.val,lt_trans i.isLt j.isLt⟩,
        hC.congr (fun w hw => (hlabel w hw).1.symm),
        (attach_neg z hz hD).congr (fun w hw => (hlabel w hw).2.1.symm),
        fun w hw _ => Fin.ext (hlabel w hw).2.2,htotal⟩

end Unity.MiddleFlags
end
