module

public import UnityRelations.MiddleRoutesDefs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis
open scoped Classical

variable {τ : Type} [Fintype τ] {p m : ℕ} {u : Fin p → ℂ} {E : τ → Multiset ℂ}

theorem zero_le [NeZero p] (hs : Monotone (N m E u)) (ht : ∑ i, N m E u i = mass E) :
    (N m E u 0 : ℝ) ≤ (mass E : ℝ) / p := by
  have h : (∑ _i : Fin p, N m E u 0) ≤ mass E :=
    (sum_le_sum fun i _ => hs (Fin.zero_le i)).trans_eq ht
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at h
  rw [le_div_iff₀ (by exact_mod_cast NeZero.pos p : (0 : ℝ) < p)]
  exact_mod_cast h

def decay (i : Fin p) : ℝ := (2:ℝ)⁻¹ ^ i.val

theorem total_decay (p : ℕ) : ∑ i : Fin p, decay i ≤ 2 := by
  unfold decay
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)⁻¹ ^ i)]
  simpa only [one_div] using sum_geometric_two_le p

theorem weight_le [NeZero p] (hs : Monotone (N m E u)) (ht : ∑ i, N m E u i = mass E) :
    (∑ i, decay i * N m E u i) ≤ 2 * (mass E : ℝ) / p := by
  have ha : Antitone (decay : Fin p → ℝ) := by
    intro i j hij
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (show i.val ≤ j.val from hij)
  have hb : Monotone (fun i => (N m E u i : ℝ)) := fun _ _ h => Nat.cast_le.mpr (hs h)
  have h := (ha.antivary hb).card_mul_sum_le_sum_mul_sum
  rw [Fintype.card_fin,← Nat.cast_sum,ht,mul_comm (p : ℝ)] at h
  rw [le_div_iff₀ (by exact_mod_cast NeZero.pos p : (0 : ℝ) < p)]
  exact h.trans (mul_le_mul_of_nonneg_right (total_decay p) (Nat.cast_nonneg _))

end Unity.MiddleRoutes
end
