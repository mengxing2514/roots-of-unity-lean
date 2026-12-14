module

public import UnityRelations.CorrelationMoments
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Harmonic

open Unity.Correlation Finset
open scoped Classical

/-! A one-sided harmonic product. The label j has weight 1/j. -/

abbrev Label (L U : ℕ) := {j : ℕ // j ∈ Ioc L U}

variable {L U : ℕ}

def param (i : Label L U) : ℝ := (i.val : ℝ)⁻¹

theorem label_gt (i : Label L U) : L < i.val := (mem_Ioc.mp i.property).1

theorem label_le (i : Label L U) : i.val ≤ U := (mem_Ioc.mp i.property).2

theorem label_pos (i : Label L U) : 0 < i.val := Nat.zero_lt_of_lt (label_gt i)

theorem param_pos (i : Label L U) : 0 < param i := by
  unfold param
  exact inv_pos.mpr (by exact_mod_cast label_pos i)

theorem param_lt (hL : 1 ≤ L) (i : Label L U) : param i < 1 := by
  have h : (1 : ℝ) < i.val := by exact_mod_cast lt_of_le_of_lt hL (label_gt i)
  exact inv_lt_one_of_one_lt₀ h

def amount (u : Label L U → ℕ) : ℕ := ∑ i, i.val * u i

def wt (u : Label L U → ℕ) : ℝ := ∏ i, param i ^ u i

def P (L U k : ℕ) : ℝ :=
  ∑' u : Label L U → ℕ, if amount u = k then wt u else 0

theorem wt_nonneg (u : Label L U → ℕ) : 0 ≤ wt u :=
  prod_nonneg fun i _ => pow_nonneg (param_pos i).le _

theorem P_nonneg (L U k : ℕ) : 0 ≤ P L U k :=
  tsum_nonneg fun u => by split <;> [exact wt_nonneg u; exact le_rfl]

theorem amount_single_le (u : Label L U → ℕ) (i : Label L U) :
    i.val * u i ≤ amount u :=
  single_le_sum (f := fun j => j.val * u j) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem digit_le (u : Label L U → ℕ) (i : Label L U) : u i ≤ amount u :=
  (Nat.le_mul_of_pos_left (u i) (label_pos i)).trans (amount_single_le u i)

theorem amount_zero (u : Label L U → ℕ) : amount u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    exact Nat.eq_zero_of_le_zero ((digit_le u i).trans h.le)
  · rintro rfl
    simp [amount]

theorem P_zero (L U : ℕ) : P L U 0 = 1 := by
  rw [P, tsum_eq_single (0 : Label L U → ℕ)]
  · simp [wt, amount_zero]
  · intro u hu
    simp [amount_zero, hu]

def shift (i : Label L U) (r : ℕ) (u : Label L U → ℕ) : Label L U → ℕ :=
  u + Pi.single i r

theorem amount_shift (i : Label L U) (r : ℕ) (u : Label L U → ℕ) :
    amount (shift i r u) = amount u + i.val * r := by
  simp [amount, shift, Pi.single_apply, mul_add, sum_add_distrib, mul_ite]

theorem wt_shift (i : Label L U) (r : ℕ) (u : Label L U → ℕ) :
    wt (shift i r u) = wt u * param i ^ r := by
  simp only [wt, shift, Pi.add_apply, pow_add, prod_mul_distrib]
  congr 1
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem wt_hasSum (hL : 1 ≤ L) :
    HasSum (wt (L := L) (U := U)) (∏ i : Label L U, (1 - param i)⁻¹) :=
  hasSum_pi (w := fun i (n : ℕ) => param i ^ n)
    (fun i n => pow_nonneg (param_pos i).le n)
    (fun i => hasSum_geometric_of_lt_one (param_pos i).le (param_lt hL i))

theorem telescope (hL : 1 ≤ L) (hU : L ≤ U) :
    (∏ i : Label L U, (1 - param i)⁻¹) = (U : ℝ) / L := by
  refine (prod_subtype (Ioc L U) (fun _ => Iff.rfl) (fun j => (1 - (j : ℝ)⁻¹)⁻¹)).symm.trans ?_
  induction U, hU using Nat.le_induction with
  | base => simp [show (L : ℝ) ≠ 0 by exact_mod_cast (show L ≠ 0 by omega)]
  | succ U hU ih =>
    rw [Finset.prod_Ioc_succ_top hU, ih, Nat.cast_succ]
    have hu : 0 < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
    have hl : 0 < (L : ℝ) := by exact_mod_cast hL
    rw [show 1 - ((U : ℝ) + 1)⁻¹ = U / ((U : ℝ) + 1) by field_simp; ring]
    field_simp

theorem P_hasSum (hL : 1 ≤ L) (hU : L ≤ U) : HasSum (P L U) ((U : ℝ) / L) := by
  rw [← telescope hL hU]
  refine ((wt_hasSum hL).tsum_fiberwise amount).congr_fun fun k => ?_
  rw [_root_.tsum_subtype]
  simp only [P, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]

def contribution (L U k r : ℕ) (i : Label L U) : ℝ :=
  if i.val * (r + 1) ≤ k then param i ^ r * P L U (k - i.val * (r + 1)) else 0

private theorem shift_inj (i : Label L U) (r : ℕ) : Function.Injective (shift i r) :=
  fun _ _ h => add_right_cancel h

private theorem in_shift (i : Label L U) (r : ℕ) {u : Label L U → ℕ} (h : r ≤ u i) :
    u ∈ Set.range (shift i r) := by
  refine ⟨u - Pi.single i r, ?_⟩
  funext j
  change u j - (Pi.single i r : Label L U → ℕ) j + (Pi.single i r : Label L U → ℕ) j = u j
  apply Nat.sub_add_cancel
  by_cases hj : j = i <;> simp [hj, h]

private theorem shift_formula (i : Label L U) (k r : ℕ) :
    (∑' u : Label L U → ℕ,
      if amount u = k ∧ r + 1 ≤ u i then wt u else 0) =
      if i.val * (r + 1) ≤ k then param i ^ (r + 1) * P L U (k - i.val * (r + 1)) else 0 := by
  rw [← (shift_inj i (r + 1)).tsum_eq]
  · split
    next h =>
      rw [P, ← tsum_mul_left]
      refine tsum_congr fun u => ?_
      have hr : r + 1 ≤ shift i (r + 1) u i := by simp [shift]
      have he : amount u + i.val * (r + 1) = k ↔ amount u = k - i.val * (r + 1) := by omega
      simp only [amount_shift, hr, and_true, he, wt_shift, mul_ite, zero_mul, mul_comm]
    next h =>
      rw [← tsum_zero (α := ℝ) (β := Label L U → ℕ)]
      refine tsum_congr fun u => ?_
      have hne : amount (shift i (r + 1) u) ≠ k := by rw [amount_shift]; omega
      simp [hne]
  · intro u hu
    apply in_shift
    by_contra h
    exact hu (by simp [h])

private theorem pointwise (u : Label L U → ℕ) (k : ℕ) :
    (k : ℝ) * (if amount u = k then wt u else 0) =
      ∑ r ∈ range k, ∑ i : Label L U, (i.val : ℝ) *
        (if amount u = k ∧ r + 1 ≤ u i then wt u else 0) := by
  by_cases hu : amount u = k
  · rw [sum_comm]
    have h (i : Label L U) : ((range k).filter (fun r => r + 1 ≤ u i)) = range (u i) := by
      ext r
      have := digit_le u i
      simp only [mem_filter, mem_range]
      omega
    simp only [hu, true_and, ite_true, ← mul_sum, ← sum_filter, h, sum_const,
      card_range, nsmul_eq_mul, ← mul_assoc, ← sum_mul]
    rw [← hu]
    simp only [amount, Nat.cast_sum, Nat.cast_mul]
  · simp [hu]

/-- Mark one occurrence, then remove its initial run of identical labels.
The index r starts at zero, so this run has length r + 1. -/
theorem recurrence (hL : 1 ≤ L) (U k : ℕ) :
    (k : ℝ) * P L U k = ∑ r ∈ range k, ∑ i : Label L U, contribution L U k r i := by
  let f := fun (r : ℕ) (i : Label L U) (u : Label L U → ℕ) =>
    (i.val : ℝ) * (if amount u = k ∧ r + 1 ≤ u i then wt u else 0)
  have hs (r : ℕ) (i : Label L U) : HasSum (f r i) (contribution L U k r i) := by
    have h' : Summable (fun u : Label L U → ℕ =>
        if amount u = k ∧ r + 1 ≤ u i then wt u else 0) := by
      refine (summable_restrict (wt_hasSum (U := U) hL).summable
        (fun u => amount u = k ∧ r + 1 ≤ u i)).congr ?_
      intro u
      by_cases h : amount u = k ∧ r + 1 ≤ u i <;> simp [h]
    have h := h'.hasSum.mul_left (i.val : ℝ)
    rw [shift_formula i k r] at h
    have hp : (i.val : ℝ) ≠ 0 := by exact_mod_cast (label_pos i).ne'
    unfold contribution
    split at h <;> rename_i hh
    · rw [ite_eq_left hh]
      convert h using 1
      unfold param
      rw [pow_succ]
      field_simp
    · rw [ite_eq_right hh, ← mul_zero (i.val : ℝ)]
      exact h
  rw [P, ← tsum_mul_left]
  refine (tsum_congr (fun u => pointwise u k)).trans ?_
  exact (hasSum_sum (s := range k) (fun r _ =>
    hasSum_sum (s := univ) (fun i _ => hs r i))).tsum_eq


end Unity.HeightUpper.Harmonic
end
