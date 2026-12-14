module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! A finite Bernstein estimate in the exact form needed by the sparse
approximation of distant rows. All probabilities are ordinary finite
sums of product weights, so the result is independent of a stochastic
integration or tail-bound API. -/

namespace Unity.BernoulliTail

open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [Fintype I] (d : ℝ)

def bit (b : Bool) : ℝ := if b then 1 else 0

def bw (b : Bool) : ℝ := if b then d else 1 - d

def weight (z : I → Bool) : ℝ := ∏ i, bw d (z i)

def mass (S : Finset (I → Bool)) : ℝ := ∑ z ∈ S, weight d z

def centered (v : I → ℝ) (z : I → Bool) : ℝ := ∑ i, v i * (bit (z i) - d)

theorem weight_nonneg (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (z : I → Bool) : 0 ≤ weight d z :=
  prod_nonneg fun i _ => by cases z i <;> simp [bw,h₀,sub_nonneg.mpr h₁]

theorem weight_sum : ∑ z : I → Bool, weight d z = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [bw]

private theorem exp_le_linear_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    exp x ≤ 1 + x + x^2 := by
  have h := (abs_le.mp (Real.exp_bound hx (n := 2) (by norm_num))).2
  simp only [show range 2 = insert 1 (range 1) by decide, sum_insert (by simp : 1 ∉ range 1),
    sum_range_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one,
    div_one, sq_abs] at h
  norm_num at h
  nlinarith [sq_nonneg x]

private theorem bit_mgf (h₀ : 0 ≤ d) (h₁ : d ≤ 1) {s : ℝ} (hs : |s| ≤ 1) :
    ∑ b : Bool, bw d b * exp (s * (bit b - d)) ≤ exp (d * s ^ 2) := by
  have hb (b : Bool) : |bit b - d| ≤ 1 := by
    cases b <;> simp [bit, abs_of_nonneg, abs_of_nonpos, h₀, h₁, sub_nonneg.mpr h₁]
  have hbw (b : Bool) : 0 ≤ bw d b := by cases b <;> simp [bw,h₀,sub_nonneg.mpr h₁]
  calc
    _ ≤ ∑ b : Bool, bw d b * (1 + s * (bit b - d) + (s * (bit b - d)) ^ 2) := by
      apply sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ (hbw b)
      exact exp_le_linear_quadratic (by
        rw [abs_mul]
        calc _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (hb b) (abs_nonneg s)
             _ ≤ 1 := by simpa using hs)
    _ ≤ 1 + d * s ^ 2 := by
      simp [bw,bit]
      nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg s)]
    _ ≤ _ := by linarith [Real.add_one_le_exp (d * s ^ 2)]

private theorem mgf (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (v : I → ℝ) (t : ℝ)
    (ht : ∀ i, |t * v i| ≤ 1) :
    ∑ z : I → Bool, weight d z * exp (t * centered d v z) ≤
      exp (t ^ 2 * (d * ∑ i, (v i)^2)) := by
  calc
    _ = ∑ z : I → Bool, ∏ i, bw d (z i) * exp (t * v i * (bit (z i) - d)) := by
      apply sum_congr rfl
      intro z _
      rw [weight,centered,mul_sum, Real.exp_sum, ← prod_mul_distrib]
      simp_rw [mul_assoc]
    _ = ∏ i, ∑ z : Bool, bw d z * exp (t * v i * (bit z - d)) := (Fintype.prod_sum (fun (i : I) (b : Bool) => bw d b * exp (t * v i * (bit b - d)))).symm
    _ ≤ ∏ i, exp (d * (t * v i)^2) := by
      apply prod_le_prod₀
      · intro i _
        exact sum_nonneg fun b _ => by
          cases b <;> simp [bw, mul_nonneg, h₀, sub_nonneg.mpr h₁, (exp_pos _).le]
      · exact fun i _ => bit_mgf d h₀ h₁ (ht i)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp_rw [mul_pow, ← mul_assoc, ← mul_sum]
      ring

theorem upper_tail (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (v : I → ℝ) {t u : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, |t * v i| ≤ 1) :
    mass d (univ.filter (fun z => u ≤ centered d v z)) ≤
      exp (t ^ 2 * (d * ∑ i, (v i)^2) - t * u) := by
  let S := univ.filter (fun z => u ≤ centered d v z)
  have he : (∑ z ∈ S, weight d z) * exp (t * u) ≤
      ∑ z, weight d z * exp (t * centered d v z) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ z ∈ S, weight d z * exp (t * centered d v z) := by
        apply sum_le_sum
        intro z hz
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg d h₀ h₁ z)
        rw [exp_le_exp]
        exact mul_le_mul_of_nonneg_left (mem_filter.mp hz).2 ht0
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show S ⊆ univ from subset_univ _)
        (fun z _ _ => mul_nonneg (weight_nonneg d h₀ h₁ z) (exp_pos _).le)
  have hh := (le_div_iff₀ (exp_pos (t*u))).mpr (he.trans (mgf d h₀ h₁ v t ht))
  simpa only [mass,← exp_sub] using hh

/-- For any chosen t up to the reciprocal increment bound, two-sided
tail mass is controlled by twice the exponential Chernoff majorant. -/
theorem abs_tail (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (v : I → ℝ) {t u : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, |t * v i| ≤ 1) :
    mass d (univ.filter (fun z => u ≤ |centered d v z|)) ≤
      2 * exp (t ^ 2 * (d * ∑ i, (v i)^2) - t * u) := by
  let S := univ.filter (fun z => u ≤ centered d v z)
  let T := univ.filter (fun z => u ≤ centered d (fun i => -v i) z)
  have hn (z : I → Bool) : centered d (fun i => -v i) z = -centered d v z := by
    simp [centered,neg_mul,sum_neg_distrib]
  have hS : univ.filter (fun z => u ≤ |centered d v z|) = S ∪ T := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_union,S,T,hn]
    by_cases hz : 0 ≤ centered d v z
    · rw [abs_of_nonneg hz]
      exact (or_iff_left_of_imp (fun h => h.trans (by linarith))).symm
    · rw [abs_of_nonpos (le_of_not_ge hz)]
      exact (or_iff_right_of_imp (fun h => h.trans (by linarith))).symm
  have hT := upper_tail d h₀ h₁ (fun i => -v i) (u := u) ht0 fun i => by simpa using ht i
  have hS' := upper_tail d h₀ h₁ v (u := u) ht0 ht
  have hsplit : mass d (S ∪ T) ≤ mass d S + mass d T := by
    unfold mass
    have he : (∑ z ∈ S ∪ T, weight d z) + (∑ z ∈ S ∩ T, weight d z) =
        (∑ z ∈ S, weight d z) + ∑ z ∈ T, weight d z := sum_union_inter
    have hn' : 0 ≤ ∑ z ∈ S ∩ T, weight d z := sum_nonneg fun z _ => weight_nonneg d h₀ h₁ z
    linarith
  rw [hS]
  have hadd := add_le_add hS' hT
  simp_rw [neg_sq] at hadd
  linarith

end
end Unity.BernoulliTail
