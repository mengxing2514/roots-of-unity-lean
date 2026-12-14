module

public import UnityRelations.LeafShiftGrid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Comparing a shifted conditional distribution with the unshifted law -/

@[expose] public section
noncomputable section
namespace Unity.LeafShift
open Unity.Correlation Finset
open scoped Classical

variable {ι α G : Type*} [Fintype ι] [Fintype α] [AddCommGroup G] {t : ι → ℝ}

private theorem hit_hasSum (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) (x : G) :
    HasSum (fun c : Config ι => weight t c * hit x (value a c)) (F a t x) := by
  have h : HasSum (fun z : Config ι => if value a z = x then weight t z else 0)
      (F a t x) := (summable_restrict (summable_weight ht hlt) (fun z => value a z = x)).hasSum
  simpa only [hit, mul_ite, mul_one, mul_zero] using h

private theorem hit_nonneg (a : ι → G) (ht : ∀ i, 0 ≤ t i) (x : G) (c : Config ι) :
    0 ≤ weight t c * hit x (value a c) := by
  apply mul_nonneg (weight_nonneg ht _)
  unfold hit
  split <;> simp

private theorem kernel_hasSum (a : ι → G) (b : ι → ℂ)
    (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) (x : G) (u : α → ℂ) (s : ℝ) :
    HasSum (fun p : Config ι × Config ι => weight t p.1 * weight t p.2 *
      kernel x u s (value (joint a b) p.1) (value (joint a b) p.2))
      (s^2 * (F a t x * F (joint a b) t (0,0)) +
        (∑ i, ∑ j, F a t x * F (joint a b) t (0,u i-u j)) -
        2*s * (∑ i, F (joint a b) t (x,u i) * F a t 0)) := by
  have hq (y : ℂ) : HasSum (fun p : Config ι × Config ι =>
      weight t p.1 * weight t p.2 * (hit x (value (joint a b) p.1).1 *
        hit ((0,y) : G × ℂ) (value (joint a b) p.2)))
      (F a t x * F (joint a b) t (0,y)) := by
    refine (hasSum_pair (hit_hasSum a ht hlt x) (hit_hasSum (joint a b) ht hlt (0,y))
      (hit_nonneg a ht x) (hit_nonneg (joint a b) ht (0,y))).congr_fun fun p => ?_
    simp only [joint_value]
    ring
  have hp (y : ℂ) : HasSum (fun p : Config ι × Config ι =>
      weight t p.1 * weight t p.2 * (hit (x,y) (value (joint a b) p.1) *
        hit (0 : G) (value (joint a b) p.2).1))
      (F (joint a b) t (x,y) * F a t 0) := by
    refine (hasSum_pair (hit_hasSum (joint a b) ht hlt (x,y)) (hit_hasSum a ht hlt 0)
      (hit_nonneg (joint a b) ht (x,y)) (hit_nonneg a ht 0)).congr_fun fun p => ?_
    simp only [joint_value]
    ring
  have hv := hasSum_sum (s := univ) fun i _ =>
    hasSum_sum (s := univ) fun j _ => hq (u i-u j)
  have hu := hasSum_sum (s := univ) fun i _ => hp (u i)
  refine ((((hq 0).mul_left (s^2)).add hv).sub (hu.mul_left (2*s))).congr_fun fun p => ?_
  simp only [kernel, ← mul_sum]
  ring

variable [IsAddTorsionFree G]

private theorem quadratic (a : ι → G) (b : ι → ℂ)
    (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    {x : G} (hx : 0 < F a t x) (u : α → ℂ) (s : ℝ) :
    0 ≤ s^2 * prob a b t 0 0 +
      (∑ i, ∑ j, prob a b t 0 (u i-u j)) - 2*s * ∑ i, prob a b t x (u i) := by
  have h0 := origin_pos a ht hlt
  have hk := kernel_hasSum a b ht hlt x u s
  have h := grid_nonneg (joint a b) ht x u s hk.summable
  rw [hk.tsum_eq] at h
  simp only [← mul_sum, ← sum_mul] at h
  simp only [prob, div_eq_mul_inv, ← sum_mul]
  field_simp
  convert h using 1 <;> ring

/-- The factors from averaging cancel on the two sides. Repeated values
are allowed, so the inequality applies to any finite empirical law. -/
theorem compare_mean (a : ι → G) (b : ι → ℂ)
    (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    {x : G} (hx : 0 < F a t x) (u : α → ℂ) :
    (∑ i, prob a b t x (u i))^2 ≤
      prob a b t 0 0 * (∑ i, ∑ j, prob a b t 0 (u i - u j)) := by
  let P := ∑ i, prob a b t x (u i)
  let Q := prob a b t 0 0
  let W := ∑ i, ∑ j, prob a b t 0 (u i - u j)
  have hQ : 0 < Q := prob_zero_pos a b ht hlt
  have h := quadratic a b ht hlt hx u (P/Q)
  calc
    P^2 ≤ P^2 + Q * ((P/Q)^2 * Q + W - 2*(P/Q)*P) :=
      le_add_of_nonneg_right (mul_nonneg hQ.le h)
    _ = Q * W := by field_simp; ring

theorem prob_le (a : ι → G) (b : ι → ℂ)
    (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    {x : G} (hx : 0 < F a t x) (y : ℂ) :
    prob a b t x y ≤ prob a b t 0 0 := by
  have h := compare_mean a b ht hlt hx (fun _ : Unit => y)
  simp only [Fintype.sum_unique, sub_self] at h
  exact le_of_sq_le_sq (by simpa only [sq] using h) (prob_zero_pos a b ht hlt).le

end Unity.LeafShift
end
