module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The numerical estimate for a prime slice

Split the vector of row ranks into its constant minimum and the
nonnegative remainder. The triangle inequality for real powers
recovers exactly max(1, p / (p-1)^u), including the endpoint u = 1.
-/

@[expose] public section

noncomputable section
namespace Unity.RoughRank
open Finset
open scoped Classical

def factor (u : ℝ) (p : ℕ) : ℝ := max 1 ((p : ℝ) / ((p : ℝ)-1)^u)

theorem one_le_factor (u : ℝ) (p : ℕ) : 1 ≤ factor u p := le_max_left _ _

private theorem sum_powers {p : ℕ} (v : Fin p → ℝ) (hv : ∀ i, 0 ≤ v i)
    {u : ℝ} (hu : 1 ≤ u) : (∑ i, v i ^ u) ≤ (∑ i, v i)^u := by
  have he {x : ℝ} (hx : 0 ≤ x) : x ^ u = x * x ^ (u-1) := by
    have hh : 1 + (u-1) ≠ 0 := by linarith
    simpa only [show 1 + (u-1) = u by ring, Real.rpow_one] using Real.rpow_add' hx hh
  have hsum : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => hv i
  rw [he hsum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [he (hv i)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hv i)
    (single_le_sum (f := v) (fun j _ => hv j) (mem_univ i)) (sub_nonneg.mpr hu)) (hv i)

private theorem minimum_cost {p : ℕ} (hp : 1 < p) {u : ℝ} (hu : 1 ≤ u)
    {a : ℝ} (ha : 0 ≤ a) :
    ((p : ℝ) * a^u) ^ (1/u) ≤ ((p : ℝ)-1)*a * (factor u p)^(1/u) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hh : 0 < (p : ℝ)-1 := by linarith
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hf : 0 ≤ factor u p := zero_le_one.trans (one_le_factor u p)
  have h : (p : ℝ) ≤ factor u p * ((p : ℝ)-1)^u :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mp (le_max_right _ _)
  have hd : 0 ≤ ((p : ℝ)-1)*a := mul_nonneg hh.le ha
  calc
    _ ≤ ((((p : ℝ)-1)*a)^u * factor u p) ^ (1/u) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      rw [Real.mul_rpow hh.le ha]
      exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ha u)).trans_eq (by ring)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hd _) hf, one_div, Real.rpow_rpow_inv hd hu'.ne']

theorem power_sum_bound {p : ℕ} (hp : 1 < p) {u : ℝ} (hu : 1 ≤ u)
    (r : Fin p → ℝ) (hr : ∀ i, 0 ≤ r i) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ j, ∑ i, r i ≤ R + r j) :
    ∑ i, r i ^ u ≤ R^u * factor u p := by
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hne : (univ : Finset (Fin p)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ r hne
  let a := r j
  let v := fun i => r i - a
  have ha : 0 ≤ a := hr j
  have hv (i) : 0 ≤ v i := sub_nonneg.mpr (hj i (mem_univ _))
  let k := (factor u p)^(1/u)
  have hf : 0 ≤ factor u p := zero_le_one.trans (one_le_factor u p)
  have hk : 1 ≤ k := Real.one_le_rpow (one_le_factor u p) (by positivity)
  have hsum : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => hv i
  have hrest : (∑ i, v i ^ u) ^ (1/u) ≤ (∑ i, v i) * k := by
    refine (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hv i) u)
      (sum_powers v hv hu) (by positivity : 0 ≤ 1/u)).trans ?_
    rw [one_div, Real.rpow_rpow_inv hsum hu'.ne']
    exact le_mul_of_one_le_right hsum hk
  have hm := Real.Lp_add_le_of_nonneg univ (f := fun _ : Fin p => a) (g := v)
    hu (fun _ _ => ha) (fun i _ => hv i)
  have he (i) : a + v i = r i := by unfold v; ring
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  have htot : ((p : ℝ)-1)*a + ∑ i, v i ≤ R := by
    simp only [v,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold a
    linarith only [h j]
  have hpow : (∑ i, r i ^ u)^(1/u) ≤ R * k := by
    refine (hm.trans (add_le_add (minimum_cost hp hu ha) hrest)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right htot (zero_le_one.trans hk)
  have h0 : 0 ≤ ∑ i, r i ^ u := sum_nonneg fun i _ => Real.rpow_nonneg (hr i) _
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hpow hu'.le
  rw [one_div, Real.rpow_inv_rpow h0 hu'.ne', Real.mul_rpow hR (zero_le_one.trans hk)] at hh
  unfold k at hh
  rwa [one_div,Real.rpow_inv_rpow hf hu'.ne'] at hh

end Unity.RoughRank
end
