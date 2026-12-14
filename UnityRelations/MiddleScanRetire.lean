module

public import UnityRelations.MiddleScanState
public import Mathlib.Tactic.LinearCombination

/-!
# The sum of the retired rows

The row partition and the difference identity determine each retired
value relative to the final common reference. Each transfer at step j
is added back precisely in the earlier rows other than its row of origin.
-/

@[expose] public section

noncomputable section
namespace Unity.MiddleScan
open Finset
open scoped Classical

variable {p : ℕ} [NeZero p] {X : Fin p → Row}

namespace Stage

variable (S : Stage X p)

theorem partition (i : Fin p) :
    X i = S.T i + S.A i + ∑ j ∈ univ.filter (fun j => S.e j = i), S.B j := by
  rw [sum_filter]
  exact (ite_eq_left i.isLt).symm.trans (S.split i)

theorem weighted : ∑ j, j.val * (S.B j).card ≤ (X 0).card + retiredSize S.T := by
  calc
    _ ≤ ∑ j, ((S.B j).card + (j.val - 1) * (S.B j).card) := by
      refine sum_le_sum fun j _ => ?_
      have hm := Nat.mul_le_mul_right (S.B j).card (show j.val ≤ 1 + (j.val - 1) by omega)
      simpa only [Nat.add_mul,one_mul] using hm
    _ = (∑ j, (S.B j).card) + charge S.B := sum_add_distrib
    _ ≤ _ := Nat.add_le_add ((Nat.le_add_right ..).trans S.count)
      ((Nat.le_add_right ..).trans S.budget)

theorem late : ∑ j ∈ univ.filter (fun j => 2 ≤ j.val), (S.B j).card ≤ retiredSize S.T := by
  rw [sum_filter]
  refine le_trans (b := charge S.B) (sum_le_sum ?_) ((Nat.le_add_right ..).trans S.budget)
  intro j _
  split
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.zero_le _

private theorem decrements (i : Fin p) :
    (∑ j, if j < i then value (S.B j) else 0) + value (S.B i) +
    (∑ j, if S.e j = i then value (S.B j) else 0) +
    (∑ j, if i < j ∧ i ≠ S.e j then value (S.B j) else 0) =
    ∑ j, value (S.B j) := by
  have he : ∀ j : Fin p,
      (if j < i then value (S.B j) else 0) + (if j = i then value (S.B j) else 0) +
      (if S.e j = i then value (S.B j) else 0) +
      (if i < j ∧ i ≠ S.e j then value (S.B j) else 0) = value (S.B j) := by
    intro j
    by_cases h0 : j = 0
    · simp [h0,S.B_zero]
    have hj := S.earlier j (Fin.pos_iff_ne_zero.mpr h0)
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h,h.ne,(hj.trans h).ne,h.not_gt]
    · simp [hj.ne]
    · by_cases hi : i = S.e j
      · simp [hi,hj.ne.symm,hj.not_gt]
      · simp [h,h.ne.symm,h.not_gt,hi,Ne.symm hi]
  have h := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using h

theorem retired_value (i : Fin p) :
    value (S.T i) = (value (X 0) - ∑ j, value (S.B j)) +
      ∑ j, if i < j ∧ i ≠ S.e j then value (S.B j) else 0 := by
  have h := S.difference i i.isLt
  rw [S.partition i,value_add,value_add,value_sum,value_child,sum_filter,sum_filter] at h
  rw [← S.decrements i]
  linear_combination h

theorem retired (u : Fin p → ℂ) (hu : ∑ i, u i = 0) :
    ∑ i, u i * value (S.T i) =
      ∑ j ∈ univ.filter (fun j => 2 ≤ j.val), prefixCoeff u S.e j * value (S.B j) := by
  calc
    _ = ∑ j, prefixCoeff u S.e j * value (S.B j) := by
      simp_rw [S.retired_value,mul_add,mul_sum]
      rw [sum_add_distrib,← sum_mul,hu,zero_mul,zero_add,sum_comm]
      refine sum_congr rfl ?_
      intro j _
      simp only [prefixCoeff,sum_filter,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
    _ = _ := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro j hj hnot
      have hsmall : ¬ 2 ≤ j.val := fun h => hnot (mem_filter.mpr ⟨hj,h⟩)
      have hem : (univ.filter (fun i => i < j ∧ i ≠ S.e j)) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro i hi
        obtain ⟨hi,he⟩ := (mem_filter.mp hi).2
        have hprev := S.earlier j ((Fin.zero_le i).trans_lt hi)
        omega
      rw [prefixCoeff,hem,sum_empty,zero_mul]

theorem retired_ok (u : Fin p → ℂ) (hx : NoZero (restore u X)) : NoZero (restore u S.T) := by
  apply hx.mono
  unfold restore
  refine sum_le_sum ?_
  intro i _
  refine Multiset.map_le_map ?_
  rw [S.partition i]
  exact (Multiset.le_add_right ..).trans (Multiset.le_add_right ..)

theorem positive (u : Fin p → ℂ) (hu : ∑ i, u i = 0) (hx : NoZero (restore u X)) :
    0 < retiredSize S.T ↔ ∃ j, 2 ≤ j.val ∧ S.B j ≠ 0 := by
  constructor
  · intro hr
    by_contra! hnone
    have hne : restore u S.T ≠ 0 := Multiset.card_pos.mp (by rw [card_restore]; exact hr)
    apply S.retired_ok u hx _ le_rfl hne
    rw [value_restore,S.retired u hu]
    refine sum_eq_zero ?_
    intro j hj
    rw [hnone j (mem_filter.mp hj).2,value_zero,mul_zero]
  · rintro ⟨j,hj,hne⟩
    exact lt_of_lt_of_le (sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,Multiset.card_pos.mpr hne⟩) S.late

end Stage
end Unity.MiddleScan
end
