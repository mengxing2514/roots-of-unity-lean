module

public import UnityRelations.HeightPackingContrast
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Int

/-! A product weight of total mass at most one on integer vectors.
A single bound for the negative logarithm of each codeword controls
the cardinality of any finite set of such words. -/

@[expose] public section
noncomputable section

namespace Unity.HeightPacking

open Finset Real

def tailWeight (a : ℕ) : ℝ := 1 / (((a : ℝ) + 1) * (a + 2))

private theorem tail_pos (a : ℕ) : 0 < tailWeight a := by
  unfold tailWeight
  positivity

private theorem tail_range (n : ℕ) :
    ∑ i ∈ range n, tailWeight i = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, tailWeight, Nat.cast_succ]
    rw [show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
    field_simp
    ring

private theorem tail_sum (A : Finset ℕ) : ∑ i ∈ A, tailWeight i ≤ 1 := by
  have sub : A ⊆ range (A.sup id + 1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (tail_pos i).le)).trans ?_
  rw [tail_range]
  exact sub_le_self _ (by positivity)

def cellWeight (z : ℤ) : ℝ := tailWeight z.natAbs / 2

theorem cell_pos (z : ℤ) : 0 < cellWeight z :=
  div_pos (tail_pos _) (by norm_num)

private theorem cell_half (A : Finset ℤ) (h : Set.InjOn Int.natAbs (A : Set ℤ)) :
    ∑ z ∈ A, cellWeight z ≤ 1/2 := by
  simp only [cellWeight, ← sum_div]
  have he := tail_sum (A.image Int.natAbs)
  rw [sum_image h] at he
  exact div_le_div_of_nonneg_right he (by norm_num)

theorem cell_sum (A : Finset ℤ) : ∑ z ∈ A, cellWeight z ≤ 1 := by
  rw [← sum_filter_add_sum_filter_not A (fun z => 0 ≤ z)]
  refine le_trans (add_le_add (cell_half _ ?_) (cell_half _ ?_)) (by norm_num)
  · intro a ha b hb e
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  · intro a ha b hb e
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega

theorem cell_cost (x R : ℝ) (hR : 1 ≤ R) :
    -Real.log (cellWeight ⌊x⌋) ≤ 7 + 2 * Real.log R + 2 * (x / R)^2 := by
  let z : ℤ := ⌊x⌋
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hfloor : (z.natAbs : ℝ) ≤ |x| + 1 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_le]
    unfold z
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x, le_abs_self x, neg_le_abs x]
  have hu : |x/R| ≤ 1 + (x/R)^2 := by
    have h := sq_nonneg (|x/R| - 1)
    rw [sub_sq, sq_abs] at h
    nlinarith only [h, sq_nonneg (x/R)]
  have hu' := mul_le_mul_of_nonneg_left hu hR'.le
  rw [abs_div, abs_of_pos hR', mul_div_cancel₀ _ hR'.ne'] at hu'
  have hub : (z.natAbs : ℝ) + 2 ≤ R * (4 + (x/R)^2) := by linarith only [hu', hR, hfloor]
  have hl := Real.log_le_log (by positivity) hub
  rw [Real.log_mul hR'.ne' (by positivity)] at hl
  have hc := Real.log_le_sub_one_of_pos (show 0 < 4 + (x/R)^2 by positivity)
  have hle := Real.log_le_log (by positivity : 0 < (z.natAbs : ℝ)+1)
    (show (z.natAbs : ℝ)+1 ≤ z.natAbs+2 by linarith)
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  change -Real.log (cellWeight z) ≤ _
  rw [cellWeight, Real.log_div (tail_pos _).ne' (by norm_num), tailWeight,
    Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul (by positivity) (by positivity)]
  linarith only [hl, hc, hle, htwo]

variable {J : Type*} [Fintype J]

def codeWeight (z : J → ℤ) : ℝ := ∏ j, cellWeight (z j)

theorem code_pos (z : J → ℤ) : 0 < codeWeight z :=
  prod_pos fun j _ => cell_pos (z j)

theorem code_sum (A : Finset (J → ℤ)) : ∑ z ∈ A, codeWeight z ≤ 1 := by
  classical
  let t (j : J) := A.image fun z => z j
  have hs : A ⊆ Fintype.piFinset t :=
    fun z hz => Fintype.mem_piFinset.mpr fun j => mem_image_of_mem _ hz
  refine (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => (code_pos z).le)).trans ?_
  unfold codeWeight
  rw [← Finset.prod_univ_sum t (fun _ => cellWeight)]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => (cell_pos _).le)
    (fun _ _ => cell_sum _)

theorem code_card {X : Type*} [Fintype X] (encode : X → J → ℤ)
    (hi : Function.Injective encode) {L : ℝ}
    (hl : ∀ x, -Real.log (codeWeight (encode x)) ≤ L) :
    (Fintype.card X : ℝ) ≤ Real.exp L := by
  classical
  have hm := code_sum (univ.image encode)
  rw [sum_image hi.injOn] at hm
  have lo (x : X) (_ : x ∈ univ) : Real.exp (-L) ≤ codeWeight (encode x) :=
    (Real.le_log_iff_exp_le (code_pos _)).mp (by linarith only [hl x])
  have hu := (sum_le_sum lo).trans hm
  rw [sum_const, nsmul_eq_mul, card_univ, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), one_mul] at hu
  exact hu

end Unity.HeightPacking
