module

public import UnityRelations.ProbeOrderMatching
public import UnityRelations.ProbeOrderGaps
public import Mathlib.Order.Prod.Lex.Basic

/-!
The coordinate order reads the large primes first. At each level it
first queries the interval boundaries, then the prefixes themselves.
-/

@[expose] public section
noncomputable section

namespace Unity.ProbeOrder
open Finset
open scoped Classical

variable {m s : ℕ} {z w : Fin s → ℂ}

abbrev Pos (m s : ℕ) := Fin m ×ₗ (Bool ×ₗ Fin s)

def level (j : Fin m) : ℕ := m - j.val

theorem level_pos (j : Fin m) : 0 < level j := Nat.sub_pos_of_lt j.isLt

def idx (j : Fin m) (b : Bool) (i : Fin s) : Pos m s := toLex (j, toLex (b, i))

theorem pos_cases (a : Pos m s) : ∃ j b i, a = idx j b i :=
  ⟨(ofLex a).1, (ofLex (ofLex a).2).1, (ofLex (ofLex a).2).2, rfl⟩

def data (m : ℕ) (z : Fin s → ℂ) (a : Pos m s) : Prop × Key m :=
  let j := (ofLex a).1
  let v := ofLex (ofLex a).2
  if v.1 then (True, pref m (level j) (z v.2))
  else (gap m z v.2.val < level j, pref m 1 1)

theorem data_first (j : Fin m) (i : Fin s) :
    data m z (idx j false i) = data m w (idx j false i) ↔
      (gap m z i.val < level j ↔ gap m w i.val < level j) := by
  change (gap m z i.val < level j, pref m 1 1) = (gap m w i.val < level j, pref m 1 1) ↔ _
  simp

theorem data_second (j : Fin m) (i : Fin s) :
    data m z (idx j true i) = data m w (idx j true i) ↔
      pref m (level j) (z i) = pref m (level j) (w i) := by
  change (True, pref m (level j) (z i)) = (True, pref m (level j) (w i)) ↔ _
  simp

theorem data_earlier (j : Fin m) (b : Bool) (i : Fin s)
    (h : ∀ a < idx j b i, data m z a = data m w a) :
    Earlier m (level j) z w := by
  intro k
  by_cases he : j.val = 0
  · rw [show level j = m by simp [level, he]]
    exact pref_end _ _ _
  let l : Fin m := ⟨j.val - 1, by omega⟩
  have hl : idx l true k < idx j b i :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl (show l < j by change j.val - 1 < j.val; omega))
  rw [show level j + 1 = level l by unfold level; change _ = m - (j.val - 1); omega]
  exact (data_second _ _).mp (h _ hl)

theorem data_gaps (j : Fin m) (i : Fin s)
    (h : ∀ a < idx j true i, data m z a = data m w a) (k : Fin s) :
    gap m z k.val < level j ↔ gap m w k.val < level j := by
  apply (data_first j k).mp
  apply h
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide : false < true))⟩)

theorem data_inj (hm : Squarefree m) (hz : Sorted m z) (hw : Sorted m w)
    (h : data m z = data m w) : z = w := by
  have hp := Nat.pos_of_ne_zero hm.ne_zero
  let j : Fin m := ⟨m - 1, by omega⟩
  funext i
  have he := (data_second j i).mp (congrFun h (idx j true i))
  rw [show level j = 1 by change m - (m - 1) = 1; omega] at he
  exact pref_inj hm (hz.root _) (hw.root _) he

end Unity.ProbeOrder
