module

public import UnityRelations.ProbeOrderCut
public import UnityRelations.ProbeOrderGaps
public import UnityRelations.ProbeStack
public import UnityRelations.ProbeOrderTransport

/-! The neighboring prefix classes determine the gap between them. -/

@[expose] public section
noncomputable section
namespace Unity.ProbeOrder
open Finset Unity.ProbeBlock Unity.ProbeStack
open scoped Classical

variable {m s p : ℕ} {z w : Fin s → ℂ} {c₁ c₂ d₁ d₂ : Fin s → ℤ}

def Marked (t₁ : Trial m z c₁) (t₂ : Trial m z c₂) (i : Fin s) : Prop :=
  Seen t₁ (gap m z i.val) (prev i) ∧ Seen t₂ (gap m z i.val) i

theorem gap_direction (hz : Sorted m z) (hw : Sorted m w) (hp : 0 < p)
    (h : Earlier m p z w) (hs : code s (gap m z) = code s (gap m w))
    {t₁ : Trial m z c₁} {t₂ : Trial m z c₂} {u₁ : Trial m w d₁} {u₂ : Trial m w d₂}
    (hr₁ : t₁.record = u₁.record) (hr₂ : t₂.record = u₂.record)
    (i : Fin s) (hm : Marked t₁ t₂ i) (hg : gap m w i.val < p) :
    gap m z i.val < p := by
  have hwe := (gap_lt hp i).mp hg
  have hze : pref m (p + 1) (z (prev i)) = pref m (p + 1) (z i) :=
    (h _).trans ((higher hwe (Nat.le_succ p)).trans (h _).symm)
  have hle : gap m z i.val ≤ p := (gap_le i).mpr hze
  by_contra hge
  have hgap : gap m z i.val = p := le_antisymm hle (le_of_not_gt hge)
  have hd : pref m p (z (prev i)) ≠ pref m p (z i) := fun he => hge ((gap_lt hp i).mpr he)
  have hi : 1 ≤ i.val := by
    by_contra h0
    have he : prev i = i := Fin.ext (show i.val - 1 = i.val by omega)
    exact hd (by rw [he])
  have hclass (a : Fin s) (ha : pref m (p + 1) (z i) = pref m (p + 1) (w a)) :
      pref m p (w i) = pref m p (w a) := by
    have hza := ha.trans (h a).symm
    rw [← hgap] at hza
    have he := (in_boundary hz i a hi).mp hza
    obtain ⟨hl, hr⟩ := code_eq hs hi i.isLt
    rw [hl, hr] at he
    exact higher ((in_boundary hw i a hi).mpr he) hg
  unfold Marked at hm
  rw [hgap] at hm
  have h₁ := hm.1.resolve_left (fun he => hd (mem_cell.mp (he.symm ▸ mem_univ i)))
  have h₂ := hm.2.resolve_left (fun he => hd (mem_cell.mp (he.symm ▸ mem_univ (prev i))).symm)
  obtain ⟨a, ha⟩ := h₁.visible hr₁ h
  obtain ⟨b, hb⟩ := h₂.visible hr₂ h
  have ea := hclass a (hze.symm.trans (higher ha (Nat.le_succ p)))
  have eb := hclass b (higher hb (Nat.le_succ p))
  exact hd (ha.trans (ea.symm.trans (eb.trans hb.symm)))

theorem visible_eq (hz : Sorted m z) (hw : Sorted m w) (hp : 0 < p)
    (h : Earlier m p z w) (hb : ∀ k : Fin s, gap m z k.val < p ↔ gap m w k.val < p)
    {t : Trial m z c₁} {u : Trial m w d₁}
    (hr : t.record = u.record) (i : Fin s) (hi : Seen t p i) :
    pref m p (z i) = pref m p (w i) := by
  have he := same_class hz hw hp hb
  rcases hi with hall | ⟨j, hj, hj'⟩
  · obtain ⟨a, _, ha⟩ := mem_image.mp hz.one
    obtain ⟨b, _, hb⟩ := mem_image.mp hw.one
    have hau : pref m p (z i) = pref m p (z a) :=
      mem_cell.mp (by rw [hall]; exact mem_univ a)
    have hbu : pref m p (w i) = pref m p (w b) :=
      (he i b).mp (mem_cell.mp (by rw [hall]; exact mem_univ b))
    rw [hau, hbu, ha, hb]
  obtain ⟨e, hm⟩ := matching t u hr h
  apply transport e (same_order (hz.mono p hp) (hw.mono p hp) he) _ ⟨j, hj, (hm j).1 hj'⟩
  intro l
  rcases le_or_gt p (t.B l).card with hl | hl
  · exact Or.inl ((hm l).1 hl)
  obtain ⟨ha, ha'⟩ := (hm l).2 hl
  exact Or.inr (((he l _).mp ha).trans ha'.symm)

end Unity.ProbeOrder
