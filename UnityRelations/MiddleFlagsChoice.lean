module

public import UnityRelations.MiddleScanPair
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A flag is either local or specifies one of the earlier rows.
The total probability of all earlier rows is 2 to the minus j. -/

@[expose] public section

noncomputable section
namespace Unity.MiddleFlags
open Finset Unity.MiddleScan
open scoped Classical

def weight (n : ℕ) : Option (Fin n) → ℝ
  | none => 1 - ((2 : ℝ)⁻¹)^n
  | some _ => ((2 : ℝ)⁻¹)^n / n

def cost (n : ℕ) (A B : Row) : ℝ :=
  2 * (((2 : ℝ)⁻¹)^n * (A.card : ℝ) + (n : ℝ) * (B.card : ℝ))

variable {n p : ℕ}

private theorem half (hn : 0 < n) : ((2 : ℝ)⁻¹)^n ≤ 1/2 := by
  simpa using (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num) (show 1 ≤ n from hn))

theorem weight_pos (hn : 0 < n) (i : Option (Fin n)) : 0 < weight n i := by
  cases i with
  | none => rw [weight]; linarith only [half hn]
  | some v => rw [weight]; positivity

theorem weight_sum (hn : 0 < n) : ∑ i, weight n i ≤ 1 := by
  rw [Fintype.sum_option]
  simp only [weight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  exact le_of_eq (sub_add_cancel ..)

private theorem none_cost (hn : 0 < n) :
    -Real.log (weight n none) ≤ 2 * ((2 : ℝ)⁻¹)^n := by
  have hp := weight_pos hn none
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [sub_le_iff_le_add,← one_div,div_le_iff₀ hp,weight]
  have ht : 0 < ((2 : ℝ)⁻¹)^n := by positivity
  nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr (half hn))]

private theorem some_cost (hn : 0 < n) (i : Fin n) :
    -Real.log (weight n (some i)) ≤ 2 * (n : ℝ) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [weight,Real.log_div (by positivity) hp.ne',Real.log_pow,Real.log_inv]
  linarith only [Real.log_le_sub_one_of_pos hp,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) hp.le]

def Label (z : Letter) (e : Fin p) (A B C D : Row) : Option (Fin n) → Prop
  | none => A = z ::ₘ C ∧ B = D
  | some v => A = C ∧ B = negate z ::ₘ D ∧ e.val = v.val

theorem Label.cost_le {z : Letter} {e : Fin p} {A B C D : Row} {d : Option (Fin n)}
    (h : Label z e A B C D d) (hn : 0 < n) :
    -Real.log (weight n d) + cost n C D ≤ cost n A B := by
  cases d with
  | none =>
    obtain ⟨rfl,rfl⟩ := h
    simp only [cost,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    linarith only [none_cost hn]
  | some v =>
    obtain ⟨rfl,rfl,_⟩ := h
    simp only [cost,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    linarith only [some_cost hn v]

/-- Remove one occurrence from the matching parent row. The argument
uses membership with multiplicity and permits coincident letters. -/
theorem peel {A B T : Row} {z : Letter} {e : Fin p} (he : e.val < n)
    (h : z ::ₘ T = child A B) :
    ∃ (C D : Row) (d : Option (Fin n)), T = child C D ∧ Label z e A B C D d := by
  have hm : z ∈ A + B.map negate := by
    change z ∈ child A B
    rw [← h]
    exact Multiset.mem_cons_self ..
  rcases Multiset.mem_add.mp hm with ha | hb
  · refine ⟨A.erase z,B,none,?_,(Multiset.cons_erase ha).symm,rfl⟩
    rw [child,← Multiset.cons_erase ha,Multiset.cons_add] at h
    exact (Multiset.cons_inj_right _).mp h
  · obtain ⟨v,hv,hz⟩ := Multiset.mem_map.mp hb
    have hneg : negate z = v := by rw [← hz]; simp [negate]
    refine ⟨A,B.erase v,some ⟨e.val,he⟩,?_,rfl,?_,rfl⟩
    · rw [child,← Multiset.cons_erase hv,Multiset.map_cons,hz,Multiset.add_cons] at h
      exact (Multiset.cons_inj_right _).mp h
    · rw [hneg,Multiset.cons_erase hv]

end Unity.MiddleFlags
end
