module

public import UnityRelations.ProbeOrderExpose
public import UnityRelations.ProbeOrderLayers
public import UnityRelations.ProbeCount
import Mathlib.Tactic.Ring

/-!
Two independent scalar experiments give a record forcing each coordinate
in at least one sixteenth of the trials. The witness for a support is
fixed before sampling, but the favorable trials may vary by coordinate.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeOrder
open Finset Unity.ProbeBlock Unity.ProbeStack
open scoped Classical

variable {m s : ℕ} {Ω : Type} [Fintype Ω]
  {z w : Fin s → ℂ} {C D : Ω → Fin s → ℤ}

abbrev Ticket (s : ℕ) := Code × Finset (Fin s) × Record s × Record s

def tickets (R : Finset (Record s)) : Finset (Ticket s) :=
  pool s ×ˢ (univ : Finset (Finset (Fin s))) ×ˢ R ×ˢ R

theorem ticket_count (R : Finset (Record s)) :
    (tickets R).card = 32 ^ s * R.card ^ 2 := by
  rw [tickets, card_product, card_pool, card_product, card_product, card_univ,
    Fintype.card_finset, Fintype.card_fin, ← mul_assoc, ← mul_pow, ← pow_two]
  rfl

def Experiment.describe (E : Experiment m z C) (u : Ω × Ω) : Ticket s :=
  (code s (gap m z), univ.filter (Marked (E.trial u.1) (E.trial u.2)),
    (E.trial u.1).record, (E.trial u.2).record)

theorem Experiment.mem (E : Experiment m z C) {R : Finset (Record s)}
    (hr : ∀ ω, (E.trial ω).record ∈ R) (u : Ω × Ω) : E.describe u ∈ tickets R :=
  mem_product.mpr ⟨mem_pool _ _, mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨hr _, hr _⟩⟩⟩

def Experiment.seenSet (E : Experiment m z C) (p : ℕ) (i : Fin s) : Finset Ω :=
  univ.filter fun ω => Seen (E.trial ω) p i

def Experiment.wins (E : Experiment m z C) (a : Pos m s) : Finset (Ω × Ω) :=
  let j := (ofLex a).1
  let b := (ofLex (ofLex a).2).1
  let i := (ofLex (ofLex a).2).2
  if b then E.seenSet (level j) i ×ˢ E.seenSet (level j) i
  else E.seenSet (gap m z i.val) (prev i) ×ˢ E.seenSet (gap m z i.val) i

theorem Experiment.wins_count (E : Experiment m z C) (a : Pos m s) :
    Fintype.card (Ω × Ω) ≤ 16 * (E.wins a).card := by
  have aux (p : ℕ) (i j : Fin s) :
      Fintype.card (Ω × Ω) ≤ 16 * (E.seenSet p i ×ˢ E.seenSet p j).card := by
    rw [Fintype.card_prod, card_product]
    have h : Fintype.card Ω ≤ 4 * (E.seenSet p i).card := E.seen p i
    have h' : Fintype.card Ω ≤ 4 * (E.seenSet p j).card := E.seen p j
    exact (Nat.mul_le_mul h h').trans_eq (by ring)
  unfold wins
  dsimp only
  split <;> exact aux _ _ _

theorem Experiment.reveals (E : Experiment m z C) (F : Experiment m w D)
    (hz : Sorted m z) (hw : Sorted m w)
    {a : Pos m s} {u v : Ω × Ω} (hu : u ∈ E.wins a)
    (hr : F.describe v = E.describe u) (h : ∀ j < a, data m z j = data m w j) :
    data m z a = data m w a := by
  have he := hr.symm
  simp only [describe, Prod.mk.injEq] at he
  obtain ⟨hs, hm, hr₁, hr₂⟩ := he
  obtain ⟨j, b, i, rfl⟩ := pos_cases a
  have hp := level_pos j
  have ha := data_earlier j b i h
  cases b with
  | false =>
    change u ∈ E.seenSet (gap m z i.val) (prev i) ×ˢ E.seenSet (gap m z i.val) i at hu
    obtain ⟨h₁, h₂⟩ := mem_product.mp hu
    have hmu : Marked (E.trial u.1) (E.trial u.2) i :=
      ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩
    have hmv : Marked (F.trial v.1) (F.trial v.2) i := by
      have hmi : i ∈ univ.filter (Marked (E.trial u.1) (E.trial u.2)) :=
        mem_filter.mpr ⟨mem_univ _, hmu⟩
      rw [hm] at hmi
      exact (mem_filter.mp hmi).2
    apply (data_first _ _).mpr
    exact ⟨gap_direction hw hz hp ha.symm hs.symm hr₁.symm hr₂.symm i hmv,
      gap_direction hz hw hp ha hs hr₁ hr₂ i hmu⟩
  | true =>
    change u ∈ E.seenSet (level j) i ×ˢ E.seenSet (level j) i at hu
    exact (data_second _ _).mpr (visible_eq hz hw hp ha (data_gaps j i h) hr₁ i
      (mem_filter.mp (mem_product.mp hu).1).2)

/-- Counting the supports of one size from the pool of single trial records. -/
theorem count [Nonempty Ω] {ι : Type} [Fintype ι] (hm : Squarefree m)
    (R : Finset (Record s)) (x : ι → Fin s → ℂ) (hx : ∀ i, Sorted m (x i))
    (hi : Function.Injective x) (c : ι → Ω → Fin s → ℤ)
    (E : ∀ i, Experiment m (x i) (c i)) (hR : ∀ i ω, ((E i).trial ω).record ∈ R) :
    Fintype.card ι ≤ (32 ^ s * R.card ^ 2) ^ 16 := by
  let f := fun i => data m (x i)
  let g := fun i => (E i).describe
  have hf : Function.Injective f := fun i j h => hi (data_inj hm (hx i) (hx j) h)
  rw [← ticket_count, ← card_univ]
  refine ProbeCount.count univ f (tickets R) (fun _ => (univ : Finset (Ω × Ω))) g
    16 (by decide) hf.injOn (fun i _ u _ => (E i).mem (hR i) u)
      (fun _ _ => univ_nonempty) ?_
  intro i _ a
  rw [card_univ]
  apply ((E i).wins_count a).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro j _ v _ hr h
  exact (E i).reveals (E j) (hx i) (hx j) hu hr h

end Unity.ProbeOrder
