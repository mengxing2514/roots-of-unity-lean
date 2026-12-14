module

public import UnityRelations.MiddleRoutesFlow
public import UnityRelations.MiddleRoutesFare

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis
open scoped Classical

variable {p m d : ℕ} [NeZero p] {u : Fin p → ℂ} {X : Fin p → Row}
  {D : Fin p → Multiset ℂ}

theorem flow_fare (m d : ℕ) (S : Scan u X) (W : Fin p → Multiset ℂ) :
    (∑ i, ∑ j, fare i j * (flow m d S W i j).card) =
      ∑ j, fare (S.e j) j * (S.B j).card := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (S.e j) (mem_univ _)]
  · by_cases h : S.e j = j <;> simp [flow, fare, h]
  · intro i _ hi
    by_cases h : i = j
    · simp [fare,h]
    · simp [flow,h,Ne.symm hi]

theorem flow_bound (S : Scan u X) :
    (∑ j, fare (S.e j) j * (S.B j).card) ≤ 2 * ((X 0).card + (retiredSize S.T : ℝ)) := by
  have h : (∑ j, (j.val : ℝ) * (S.B j).card) ≤ (X 0).card + (retiredSize S.T : ℝ) := by
    exact_mod_cast S.weighted
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => by
    by_cases hj : j = 0
    · simp [hj,S.B_zero]
    · rw [← mul_assoc]
      have he := S.earlier j (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj))
      have ht : ((S.e j).val : ℝ) ≤ j.val := by exact_mod_cast he.le
      rw [fare, ite_eq_right he.ne]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)

theorem send (S : Scan u X) (hD : ∀ i, projected m d (X i) ≤ D i) :
    ∃ f : ∀ i, ↥(D i) → Fin p,
      (∀ j, projected m d (child (S.A j) (S.B j)) ≤ ∑ i, alloc (D i) (f i) j) ∧
      (∑ i, ∑ x : D i, fare i (f i x)) ≤
        2 * ((D 0).card + (retiredSize S.T : ℝ)) := by
  obtain ⟨f,W,hW,hf⟩ := realize_flow S hD
  refine ⟨f,fun j => ?_,?_⟩
  · simp_rw [hf]
    exact flow_child m d S W hW j
  · simp_rw [fare_alloc, hf]
    rw [flow_fare]
    refine (flow_bound S).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left ?_ _) (by norm_num))
    have h := Multiset.card_le_card (hD 0)
    rw [projected_card] at h
    exact_mod_cast h

end Unity.MiddleRoutes
end
