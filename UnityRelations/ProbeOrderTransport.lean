module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
Together, visible prefixes and the known interval cuts force each
visible class. The argument uses the cardinality of a strict lower set.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeOrder
open Finset
open scoped Classical

variable {ι α : Type} [Fintype ι] [LinearOrder α] {f g : ι → α}

private theorem no_loss (e : Equiv.Perm ι) (hs : ∀ i j, f i < f j ↔ g i < g j)
    (hm : ∀ j, f j = g (e j) ∨ g j = g (e j))
    {i : ι} (hv : ∃ j, f i = f j ∧ f j = g (e j)) : ¬ f i < g i := by
  intro hlt
  obtain ⟨j, hj, hj'⟩ := hv
  let S := univ.filter fun k => f k < f i
  have hnot : j ∉ S := fun h => (mem_filter.mp h).2.ne hj.symm
  have hsub : Set.MapsTo e (↑(insert j S) : Set ι) S := by
    intro k hk
    apply mem_filter.mpr
    refine ⟨mem_univ _, (hs _ _).mpr ?_⟩
    rcases mem_insert.mp hk with rfl | h
    · exact (hj.trans hj').symm.trans_lt hlt
    · have hk' := (mem_filter.mp h).2
      rcases hm k with ha | hb
      · exact ha.symm.trans_lt (hk'.trans hlt)
      · exact hb.symm.trans_lt ((hs _ _).mp hk')
  have h := card_le_card_of_injOn _ hsub e.injective.injOn
  rw [card_insert_of_notMem hnot] at h
  omega

theorem transport (e : Equiv.Perm ι) (hs : ∀ i j, f i < f j ↔ g i < g j)
    (hm : ∀ j, f j = g (e j) ∨ g j = g (e j))
    {i : ι} (hv : ∃ j, f i = f j ∧ f j = g (e j)) : f i = g i := by
  have h₁ := no_loss e hs hm hv
  have h₂ : ¬ g i < f i := no_loss (α := αᵒᵈ) (f := f) (g := g) e
    (fun i j => hs j i) hm hv
  exact le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)

omit [Fintype ι] in
theorem same_order [LinearOrder ι] (hf : Monotone f) (hg : Monotone g)
    (he : ∀ i j, f i = f j ↔ g i = g j) (i j : ι) : f i < f j ↔ g i < g j := by
  constructor
  · intro h
    have hij : i < j := lt_of_not_ge fun h' => h.not_ge (hf h')
    exact lt_of_le_of_ne (hg hij.le) (fun h' => h.ne ((he i j).mpr h'))
  · intro h
    have hij : i < j := lt_of_not_ge fun h' => h.not_ge (hg h')
    exact lt_of_le_of_ne (hf hij.le) (fun h' => h.ne ((he i j).mp h'))

end Unity.ProbeOrder
