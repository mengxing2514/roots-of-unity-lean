module

public import UnityRelations.MiddleRetire
public import UnityRelations.MiddleAxisRows
public import UnityRelations.LeafBookBatch

/-!
# Returning from all children of a middle axis

The flags determine which earlier row supplied each nonempty B list.
After entering the retired coefficients in the book the row partition
recovers the complete register with all multiplicities.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleReturn
open Finset Unity.MiddleScan Unity.MiddleAxis Unity.LeafBook
open scoped Classical

variable {α τ : Type} {p m d H D : ℕ} [NeZero p] {u : Fin p → ℂ} {C ρ : ℝ}

theorem retired_le {x : Row} (S : Scan u (rows m d u x))
    (h : restore u (rows m d u x) = x) : restore u S.T ≤ x := by
  refine le_trans ?_ (le_of_eq h)
  unfold restore
  refine sum_le_sum ?_
  intro i _
  refine Multiset.map_le_map ?_
  rw [S.split i]
  exact (Multiset.le_add_right ..).trans (Multiset.le_add_right ..)

private theorem retired_eq {X : Fin p → Row} (S : Scan u X) (e : Fin p → Fin p)
    (he : ∀ j, S.B j ≠ 0 → S.e j = e j) :
    value (restore u S.T) = ∑ j ∈ univ.filter (fun j => 2 ≤ j.val),
      prefixCoeff u e j * value (S.B j) := by
  rw [value_restore,S.retired]
  refine sum_congr rfl ?_
  intro j _
  by_cases h : S.B j = 0
  · simp [h]
  · simp only [prefixCoeff,he j h]

private theorem partition {X : Fin p → Row} (S : Scan u X) (e : Fin p → Fin p)
    (he : ∀ j, S.B j ≠ 0 → S.e j = e j) :
    restore u S.T + restore u (fun i => S.A i +
      ∑ j ∈ univ.filter (fun j => e j = i), S.B j) = restore u X := by
  unfold restore
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  have hb : (∑ j ∈ univ.filter (fun j => e j = i), S.B j) =
      ∑ j ∈ univ.filter (fun j => S.e j = i), S.B j := by
    rw [sum_filter,sum_filter]
    refine sum_congr rfl ?_
    intro j _
    by_cases h : S.B j = 0
    · simp [h]
    · rw [he j h]
  simp only [← Multiset.map_add,hb,← add_assoc,← S.split i]

variable (V : Batch α H) (L : α → τ → Row)
    (S : ∀ w t, Scan u (rows m d u (L w t))) (e₀ : τ → Fin p → Fin p)

/-- The retired sum is a linear readout of the earlier variables. -/
theorem known_value
    (hB : ∀ t j, KnownRow V.s V.book (fun w => (S w t).B j))
    (he : ∀ w ∈ V.s, ∀ t j, (S w t).B j ≠ 0 → (S w t).e j = e₀ t j) :
    ∀ t, Known V.s V.book (fun w => value (restore u (S w t).T)) := by
  intro t
  let J : Finset (Fin p) := univ.filter fun j => 2 ≤ j.val
  obtain ⟨b,hb⟩ := Known.sum J
    (fun j w => prefixCoeff u (e₀ t) j * value ((S w t).B j))
    (fun j _ => (hB t j).value.mul (prefixCoeff u (e₀ t) j))
  exact ⟨b,fun w hw => (hb w hw).trans (retired_eq (S w t) (e₀ t) (he w hw t)).symm⟩

/-- Identify the roots of every retired row while leaving the coefficients free. -/
theorem select [Fintype τ]
    (hB : ∀ t j, KnownRow V.s V.book (fun w => (S w t).B j))
    (he : ∀ w ∈ V.s, ∀ t j, (S w t).B j ≠ 0 → (S w t).e j = e₀ t j)
    (hp : ∀ w ∈ V.s, ∀ t, ∀ z ∈ restore u (S w t).T, z.1 ^ D = 1)
    (hC : 1 ≤ C) (hρ : 1 ≤ ρ) (hb : RowSpace.Bound C D ρ) :
    ∃ v ⊆ V.s, v.Nonempty ∧ ∃ P : τ → Multiset ℂ,
      (∀ w ∈ v, ∀ t, (restore u (S w t).T).map Prod.fst = P t) ∧
      ∀ w ∈ v, Real.log V.s.card ≤ Real.log v.card +
        (∑ t, ((restore u (S w t).T).card : ℝ)) * (Real.log ρ + (Real.log 2 + 2 * Real.log C)) := by
  refine MiddleRetire.select V.s V.book V.ne u (fun w t => (S w t).B) e₀
    (fun w t => restore u (S w t).T) (fun t j _ => hB t j) hp
    (fun w _ t => (S w t).retired_ok) (fun w hw t => retired_eq (S w t) (e₀ t) (he w hw t))
    ?_ ?_ hC hρ hb
  · intro w _ t
    rw [card_restore]
    exact (S w t).late
  · intro w _ t
    rw [card_restore]
    exact (S w t).positive

/-- Restore the current digit on A and B and add back the retired list,
whose digits were already restored. -/
theorem finish
    (hA : ∀ t j, KnownRow V.s V.book (fun w => (S w t).A j))
    (hB : ∀ t j, KnownRow V.s V.book (fun w => (S w t).B j))
    (he : ∀ w ∈ V.s, ∀ t j, (S w t).B j ≠ 0 → (S w t).e j = e₀ t j)
    (hrestore : ∀ w ∈ V.s, ∀ t, restore u (rows m d u (L w t)) = L w t)
    (W : Batch α H) (hnext : V.Next W)
    (hR : ∀ t, KnownRow W.s W.book (fun w => restore u (S w t).T)) :
    ∀ t, KnownRow W.s W.book (fun w => L w t) := by
  intro t
  let sent := fun w i => (S w t).A i +
    ∑ j ∈ univ.filter (fun j => e₀ t j = i), (S w t).B j
  have hsent : KnownRow V.s V.book (fun w => restore u (sent w)) := by
    refine KnownRow.restore u sent ?_
    intro i
    exact (hA t i).add (KnownRow.sum (univ.filter fun j => e₀ t j = i)
      (fun j w => (S w t).B j) (fun j _ => hB t j))
  refine ((hR t).add (hnext.row hsent)).congr ?_
  intro w hw
  exact (partition (S w t) (e₀ t) (he w (hnext.1 hw) t)).trans (hrestore w (hnext.1 hw) t)

end Unity.MiddleReturn
end
