module

public import UnityRelations.MiddleRetireSpace
public import UnityRelations.MiddleRetireSelect

/-!
# Selecting the retired root multisets on a common family

An active component has positive length on every remaining sample.
First identify this length with weights 2 to the minus length, then fix
the roots by the row bound in the known span. Inactive components are free.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleRetire
open Finset Unity.MiddleScan Unity.LeafBook
open scoped Classical

variable {α τ ι : Type} {D p : ℕ} {C ρ : ℝ}

private theorem one (s : Finset α) (U : Book α) (hs : s.Nonempty)
    (J : Finset ι) (g : ι → ℂ) (B : α → ι → Row) (R : α → Row)
    (hB : ∀ j ∈ J, KnownRow s U (fun w => B w j))
    (hp : ∀ w ∈ s, ∀ z ∈ R w, z.1 ^ D = 1) (hn : ∀ w ∈ s, NoZero (R w))
    (hv : ∀ w ∈ s, value (R w) = ∑ j ∈ J, g j * value (B w j))
    (hl : ∀ w ∈ s, (∑ j ∈ J, (B w j).card) ≤ (R w).card)
    (hpos : ∀ w ∈ s, 0 < (R w).card → ∃ j ∈ J, B w j ≠ 0)
    (hC : 1 ≤ C) (hρ : 1 ≤ ρ) (hb : RowSpace.Bound C D ρ) :
    ∃ v ⊆ s, v.Nonempty ∧ ∃ P : Multiset ℂ,
      (∀ w ∈ v, (R w).map Prod.fst = P) ∧
      ∀ w ∈ v, Real.log s.card ≤ Real.log v.card +
        ((R w).card : ℝ) * (Real.log ρ + (Real.log 2 + 2 * Real.log C)) := by
  by_cases hex : ∃ a ∈ s, R a ≠ 0
  · obtain ⟨a,ha,hne⟩ := hex
    obtain ⟨j,hj,hj0⟩ := hpos a ha (Multiset.card_pos.mpr hne)
    have hactive (w : α) (hw : w ∈ s) : 0 < (R w).card := by
      have he : (B a j).card = (B w j).card := (hB j hj).card_eq ha hw
      have hjw : 0 < (B w j).card := (Multiset.card_pos.mpr hj0).trans_eq he
      exact hjw.trans_le ((single_le_sum (f := fun i => (B w i).card)
        (fun _ _ => Nat.zero_le _) hj).trans (hl w hw))
    obtain ⟨t,ht,htn,n,hlen,hprice⟩ := pick_length s hs (fun w => (R w).card) hactive
    have hbound := roots_bound t htn U J g B R n (fun k hk => (hB k hk).mono ht)
      (fun w hw => hp w (ht hw)) (fun w hw => hn w (ht hw))
      (fun w hw => hv w (ht hw)) (fun w hw => hl w (ht hw)) hlen hC hρ hb
    obtain ⟨v,hv,hvn,P,he,hbill⟩ :=
      pick_roots t htn (fun w => (R w).map Prod.fst) hC hρ hbound
    refine ⟨v,hv.trans ht,hvn,P,he,fun w hw => ?_⟩
    rw [show (R w).card = n from hlen w (hv hw)]
    linarith only [hprice,hbill]
  · push Not at hex
    exact ⟨s,Subset.refl _,hs,0,fun w hw => by simp [hex w hw],
      fun w hw => by simp [hex w hw]⟩

private theorem select_on (s : Finset α) (U : Book α) (hs : s.Nonempty)
    (J : Finset ι) (g : τ → ι → ℂ) (B : α → τ → ι → Row) (R : α → τ → Row)
    (hB : ∀ t, ∀ j ∈ J, KnownRow s U (fun w => B w t j))
    (hp : ∀ w ∈ s, ∀ t, ∀ z ∈ R w t, z.1 ^ D = 1)
    (hn : ∀ w ∈ s, ∀ t, NoZero (R w t))
    (hv : ∀ w ∈ s, ∀ t, value (R w t) = ∑ j ∈ J, g t j * value (B w t j))
    (hl : ∀ w ∈ s, ∀ t, (∑ j ∈ J, (B w t j).card) ≤ (R w t).card)
    (hpos : ∀ w ∈ s, ∀ t, 0 < (R w t).card → ∃ j ∈ J, B w t j ≠ 0)
    (hC : 1 ≤ C) (hρ : 1 ≤ ρ) (hb : RowSpace.Bound C D ρ) (I : Finset τ) :
    ∃ v ⊆ s, v.Nonempty ∧ ∃ P : τ → Multiset ℂ,
      (∀ w ∈ v, ∀ t ∈ I, (R w t).map Prod.fst = P t) ∧
      ∀ w ∈ v, Real.log s.card ≤ Real.log v.card +
        (∑ t ∈ I, ((R w t).card : ℝ)) * (Real.log ρ + (Real.log 2 + 2 * Real.log C)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨s,Subset.refl _,hs,fun _ => 0,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨r,hr,hrn,P,hP,hcost⟩ := ih
    obtain ⟨v,ht,htn,Q,hQ,hprice⟩ := one r U hrn J (g i) (fun w => B w i) (fun w => R w i)
      (fun j hj => (hB i j hj).mono hr)
      (fun w hw => hp w (hr hw) i) (fun w hw => hn w (hr hw) i)
      (fun w hw => hv w (hr hw) i) (fun w hw => hl w (hr hw) i)
      (fun w hw => hpos w (hr hw) i) hC hρ hb
    refine ⟨v,ht.trans hr,htn,Function.update P i Q,?_,?_⟩
    · intro w hw t ht'
      rcases mem_insert.mp ht' with rfl | ht'
      · rw [Function.update_self]
        exact hQ w hw
      · have hti : t ≠ i := fun h => hi (h ▸ ht')
        rw [Function.update_of_ne hti]
        exact hP w (ht hw) t ht'
    · intro w hw
      rw [sum_insert hi,add_mul]
      linarith only [hcost w (ht hw),hprice w hw]

/-- Identify all retired root multisets and the exact cost on each
retained sample. There is no charge for an empty component. -/
theorem select [Fintype τ] (s : Finset α) (U : Book α) (hs : s.Nonempty)
    (u : Fin p → ℂ) (B : α → τ → Fin p → Row)
    (e₀ : τ → Fin p → Fin p) (R : α → τ → Row)
    (hB : ∀ t, ∀ j : Fin p, 2 ≤ j.val → KnownRow s U (fun w => B w t j))
    (hp : ∀ w ∈ s, ∀ t, ∀ z ∈ R w t, z.1 ^ D = 1)
    (hn : ∀ w ∈ s, ∀ t, NoZero (R w t))
    (hv : ∀ w ∈ s, ∀ t, value (R w t) =
      ∑ j ∈ univ.filter (fun j => 2 ≤ j.val), prefixCoeff u (e₀ t) j * value (B w t j))
    (hl : ∀ w ∈ s, ∀ t, (∑ j ∈ univ.filter (fun j => 2 ≤ j.val), (B w t j).card) ≤
      (R w t).card)
    (hpos : ∀ w ∈ s, ∀ t, 0 < (R w t).card ↔ ∃ j, 2 ≤ j.val ∧ B w t j ≠ 0)
    (hC : 1 ≤ C) (hρ : 1 ≤ ρ) (hb : RowSpace.Bound C D ρ) :
    ∃ v ⊆ s, v.Nonempty ∧ ∃ P : τ → Multiset ℂ,
      (∀ w ∈ v, ∀ t, (R w t).map Prod.fst = P t) ∧
      ∀ w ∈ v, Real.log s.card ≤ Real.log v.card +
        (∑ t, ((R w t).card : ℝ)) * (Real.log ρ + (Real.log 2 + 2 * Real.log C)) := by
  let J : Finset (Fin p) := univ.filter fun j => 2 ≤ j.val
  have ha (w : α) (hw : w ∈ s) (t : τ) (h : 0 < (R w t).card) :
      ∃ j ∈ J, B w t j ≠ 0 := by
    obtain ⟨j,hj,he⟩ := (hpos w hw t).mp h
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,he⟩
  obtain ⟨v,hv',hvn,P,hP,hcost⟩ := select_on s U hs J (fun t => prefixCoeff u (e₀ t))
    B R (fun t j hj => hB t j (mem_filter.mp hj).2) hp hn hv hl ha hC hρ hb univ
  exact ⟨v,hv',hvn,P,fun w hw t => hP w hw t (mem_univ _),hcost⟩

end Unity.MiddleRetire
end
