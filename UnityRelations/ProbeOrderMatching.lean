module

public import UnityRelations.ProbeOrderDigits
public import UnityRelations.ProbeBlockMatching

/-!
Comparing records. A packet at least as large as the threshold reveals
the whole prefix of each of its entries. A smaller packet stays entirely
in its anchor's prefix class.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeOrder
open Finset Unity.ProbeBlock
open scoped Classical

variable {s m p : ℕ} {z w : Fin s → ℂ} {c d : Fin s → ℤ}

def Hit (t : Trial m z c) (p : ℕ) (i : Fin s) : Prop :=
  ∃ j, pref m p (z i) = pref m p (z j) ∧ p ≤ (t.B j).card

theorem anchor_pref (t : Trial m z c) (i : Fin s) (hi : (t.B i).card < p) :
    pref m p (z i) = pref m p (z (t.a i)) := by
  apply pref_eq_iff.mpr
  intro q hq
  exact digit_eq (fun h => t.above i _ (t.anchor i) q h (hi.trans_le hq))

def Earlier (m p : ℕ) (z w : Fin s → ℂ) : Prop :=
  ∀ i, pref m (p+1) (z i) = pref m (p+1) (w i)

theorem Earlier.symm (h : Earlier m p z w) : Earlier m p w z := fun i => (h i).symm

theorem matching (t : Trial m z c) (u : Trial m w d) (hr : t.record = u.record)
    (h : Earlier m p z w) :
    ∃ e : Equiv.Perm (Fin s), ∀ i,
      (p ≤ (t.B i).card → pref m p (z i) = pref m p (w (e i))) ∧
      ((t.B i).card < p → pref m p (z i) = pref m p (z (t.a i)) ∧
        pref m p (w (e i)) = pref m p (w (t.a i))) := by
  obtain ⟨e, he⟩ := t.matching u hr
  refine ⟨e, fun i => ?_⟩
  obtain ⟨hs, ha, hv⟩ := he i
  constructor
  · intro hi
    apply pref_eq_iff.mpr
    intro q hq
    rcases le_or_gt q (t.B i).card with hl | hl
    · exact digit_eq (fun hq' => hv q hq' hl)
    have hz := anchor_pref t i hl
    have hw := anchor_pref u (e i) (show (u.B (e i)).card < q by omega)
    rw [← ha] at hw
    exact (pref_eq_iff.mp hz q le_rfl).trans
      ((pref_eq_iff.mp (h (t.a i)) q (by omega)).trans (pref_eq_iff.mp hw q le_rfl).symm)
  · intro hi
    exact ⟨anchor_pref t i hi, by rw [ha]; exact anchor_pref u _ (by omega)⟩

theorem Hit.visible {t : Trial m z c} {u : Trial m w d} {i : Fin s}
    (hit : Hit t p i) (hr : t.record = u.record) (h : Earlier m p z w) :
    ∃ j, pref m p (z i) = pref m p (w j) := by
  obtain ⟨e, he⟩ := matching t u hr h
  obtain ⟨j, hj, hj'⟩ := hit
  exact ⟨e j, hj.trans ((he j).1 hj')⟩

end Unity.ProbeOrder
