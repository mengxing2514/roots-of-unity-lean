module

public import UnityRelations.LeafPotentialDefs
import Mathlib.Tactic.FieldSimp

/-! # Charging a feasible translation to the coefficient bounds -/

@[expose] public section
noncomputable section
namespace Unity.LeafPotential
open Unity.Correlation Finset
open scoped Classical

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {P H : ℕ} {x : G}

private def charge (c : ι → ℤ) : Config ι := fun i => ((c i).toNat, (-c i).toNat)

private theorem charge_value (a : ι → G) (c : ι → ℤ) (u : Config ι) :
    value a (u + charge c) = value a u + ∑ i, c i • a i := by
  rw [value, value, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, charge]
  congr 1
  omega

private theorem charge_weight (c : ι → ℤ) (u : Config ι) :
    weight (t P) (u + charge c) = weight (t P) u * rate P ^ (∑ i, (c i).natAbs) := by
  rw [weight, weight, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [t, Pi.add_apply, Prod.fst_add, Prod.snd_add, charge, ← pow_add]
  congr 1
  omega

/-- Translating every origin configuration by the positive and negative
parts of a witness gives a subfamily in the prescribed fibre. -/
theorem F_translate (a : ι → G) (hP : 2 ≤ P) (c : ι → ℤ)
    (hc : ∑ i, c i • a i = x) :
    F a (t P) 0 * rate P ^ (∑ i, (c i).natAbs) ≤ F a (t P) x := by
  have hs (y : G) := summable_restrict (summable_weight (ι := ι) (t_nonneg hP)
    (t_lt_one hP)) (fun u => value a u = y)
  rw [F, F, ← tsum_mul_right]
  refine Summable.tsum_le_tsum_of_inj (fun u => u + charge c)
    (fun _ _ h => add_right_cancel h)
    (fun _ _ => by split <;> [exact weight_nonneg (t_nonneg hP) _; exact le_rfl]) ?_
    ((hs 0).mul_right _) (hs x)
  intro u
  simp [charge_value, charge_weight, hc, ite_mul]

theorem F_pos (a : ι → G) (hP : 2 ≤ P) (c : ι → ℤ)
    (hc : ∑ i, c i • a i = x) : 0 < F a (t P) x :=
  lt_of_lt_of_le (mul_pos (F_origin a hP) (pow_pos (rate_pos hP) _)) (F_translate a hP c hc)

theorem neg_log_rate_le (hP : 2 ≤ P) : -Real.log (rate P) ≤ 2 / (P : ℝ)^6 := by
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h6 : (2 : ℝ) ≤ (P : ℝ)^6 :=
    hp.trans (le_self_pow₀ (by linarith) (by decide))
  have hp0 : 0 < (P : ℝ) := by linarith
  have hi : (rate P)⁻¹ ≤ 1 + 2 / (P : ℝ)^6 := by
    rw [inv_le_iff_one_le_mul₀ (rate_pos hP)]
    unfold rate
    field_simp
    nlinarith
  linarith [Real.one_sub_inv_le_log_of_pos (rate_pos hP)]

theorem E_le (a : ι → G) (hP : 2 ≤ P) (c : ι → ℤ)
    (hc : ∑ i, c i • a i = x) (hH : ∀ i, (c i).natAbs ≤ H) :
    E a P x ≤ 2 * (H : ℝ) * Fintype.card ι / (P : ℝ)^6 := by
  let m := ∑ i, (c i).natAbs
  have hm : (m : ℝ) ≤ (Fintype.card ι : ℝ) * H := by
    have h : m ≤ Fintype.card ι * H := by
      calc
        _ ≤ ∑ _i : ι, H := sum_le_sum fun i _ => hH i
        _ = _ := by simp
    exact_mod_cast h
  have hlog := Real.log_le_log
    (mul_pos (F_origin a hP) (pow_pos (rate_pos hP) m)) (F_translate a hP c hc)
  rw [Real.log_mul (F_origin a hP).ne' (pow_pos (rate_pos hP) m).ne', Real.log_pow] at hlog
  calc
    E a P x ≤ (m : ℝ) * -Real.log (rate P) := by unfold E; linarith only [hlog]
    _ ≤ (m : ℝ) * (2 / (P : ℝ)^6) :=
      mul_le_mul_of_nonneg_left (neg_log_rate_le hP) (Nat.cast_nonneg _)
    _ ≤ ((Fintype.card ι : ℝ) * H) * (2 / (P : ℝ)^6) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

end Unity.LeafPotential
end
