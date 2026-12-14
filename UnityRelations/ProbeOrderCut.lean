module

public import UnityRelations.ProbeOrderMatching

/-!
If an interval is not hit at its own threshold, every packet it meets is
contained in it. Such an interval has vanishing scalar sum. A nonvanishing
test for a cut therefore exposes the corresponding prefix.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeOrder
open Finset Unity.ProbeBlock
open scoped Classical

variable {s m p : ℕ} {z : Fin s → ℂ} {c : Fin s → ℤ}

def cell (m p : ℕ) (z : Fin s → ℂ) (i : Fin s) : Finset (Fin s) :=
  univ.filter fun j => pref m p (z i) = pref m p (z j)

@[simp] theorem mem_cell {i j : Fin s} :
    j ∈ cell m p z i ↔ pref m p (z i) = pref m p (z j) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem enclosed_zero (t : Trial m z c) (I : Finset (Fin s))
    (h : ∀ i ∈ I, t.B i ⊆ I) : (∑ i ∈ I, (c i : ℂ) * z i) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := I.image t.B)
    (g := t.B) (fun i hi => mem_image_of_mem _ hi)]
  apply Finset.sum_eq_zero
  intro X hX
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
  have he : I.filter (fun j => t.B j = t.B i) = t.B i := by
    ext j
    rw [mem_filter]
    constructor
    · rintro ⟨_, hj⟩
      rw [← hj]
      exact t.self _
    · exact fun hj => ⟨h i hi hj, t.same i j hj⟩
  rw [he]
  exact t.zero i

theorem hit_of_cut (t : Trial m z c) (i : Fin s)
    (hne : (∑ j ∈ cell m p z i, (c j : ℂ) * z j) ≠ 0) : Hit t p i := by
  by_contra hn
  apply hne
  apply enclosed_zero t
  intro j hj k hk
  have h0 := mem_cell.mp hj
  have hs : (t.B j).card < p := lt_of_not_ge (fun h => hn ⟨j, h0, h⟩)
  apply mem_cell.mpr
  apply h0.trans
  apply pref_eq_iff.mpr
  intro q hq
  exact digit_eq (fun h => t.above j k hk q h (hs.trans_le hq))

variable {Ω : Type} [Fintype Ω] {C : Ω → Fin s → ℤ}

/-- A family of scalar partitions crossing every nonconstant cut frequently. -/
structure Experiment (m : ℕ) (z : Fin s → ℂ) (C : Ω → Fin s → ℤ) where
  trial : ∀ ω, Trial m z (C ω)
  cuts : ∀ I : Finset (Fin s), I.Nonempty → I ≠ univ →
    Fintype.card Ω ≤ 4 * (univ.filter fun ω => (∑ i ∈ I, (C ω i : ℂ) * z i) ≠ 0).card

/-- A constant class needs no probe because it contains the normalized root. -/
def Seen (t : Trial m z c) (p : ℕ) (i : Fin s) := cell m p z i = univ ∨ Hit t p i

theorem Experiment.seen (E : Experiment m z C) (p : ℕ) (i : Fin s) :
    Fintype.card Ω ≤ 4 * (univ.filter fun ω => Seen (E.trial ω) p i).card := by
  by_cases he : cell m p z i = univ
  · simp only [Seen, he, true_or, filter_true, card_univ]
    omega
  apply (E.cuts _ ⟨i, mem_cell.mpr rfl⟩ he).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro ω hω
  exact mem_filter.mpr ⟨mem_univ _, Or.inr (hit_of_cut _ i (mem_filter.mp hω).2)⟩

end Unity.ProbeOrder
