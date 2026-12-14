module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Triangular contrasts along a prime coordinate. The first output is
the difference between the first entry and the average of the remaining
entries. All later outputs depend only on those remaining entries. -/

@[expose] public section
noncomputable section

namespace Unity.HeightPacking

open Finset Real

def contrast : (n : ℕ) → (Fin (n+1) → ℝ) → Fin n → ℝ
  | 0, _ => Fin.elim0
  | n+1, x => Fin.cons (x 0 - (∑ i : Fin (n+1), x i.succ) / ((n : ℝ)+1))
      (contrast n (fun i => x i.succ))

def scale : (n : ℕ) → Fin n → ℝ
  | 0 => Fin.elim0
  | n+1 => Fin.cons (((n : ℝ)+2) / ((n : ℝ)+1)) (scale n)

theorem scale_ge (n : ℕ) (i : Fin n) : 1 ≤ scale n i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [scale, Fin.cons_zero, le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)]
      linarith
    · rw [scale, Fin.cons_succ]
      exact ih j

theorem scale_pos (n : ℕ) (i : Fin n) : 0 < scale n i :=
  zero_lt_one.trans_le (scale_ge n i)

theorem scale_prod (n : ℕ) : ∏ i, scale n i = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, scale, Fin.cons_zero]
    simp only [Fin.cons_succ, ih, Nat.cast_succ]
    rw [div_mul_cancel₀ _ (by positivity)]
    ring

theorem scale_log_sum (n : ℕ) :
    ∑ i, Real.log (scale n i) = Real.log ((n : ℝ) + 1) := by
  rw [← Real.log_prod (fun i _ => (scale_pos n i).ne'), scale_prod]

theorem contrast_sub (n : ℕ) (x y : Fin (n+1) → ℝ) (i : Fin n) :
    contrast n (fun j => x j - y j) i = contrast n x i - contrast n y i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [contrast, Fin.cons_zero, sum_sub_distrib]
      ring
    · simp only [contrast, Fin.cons_succ]
      exact ih (fun l => x l.succ) (fun l => y l.succ) j

theorem contrast_const (n : ℕ) (c : ℝ) (i : Fin n) :
    contrast n (fun _ => c) i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [contrast, Fin.cons_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_succ]
      rw [mul_comm, mul_div_cancel_right₀ _ (by positivity), sub_self]
    · simpa only [contrast, Fin.cons_succ] using ih j

private theorem mean_split (a t u : ℝ) (hu : 0 < u) :
    (a - t/u)^2 / ((u+1)/u) + (a+t)^2/(u+1) = a^2 + t^2/u := by
  have hv : 0 < u + 1 := by positivity
  field_simp
  ring

/-- Exact orthogonal decomposition, with the final mean retained. -/
theorem contrast_energy (n : ℕ) (x : Fin (n+1) → ℝ) :
    (∑ j, (contrast n x j)^2 / scale n j) + (∑ i, x i)^2 / ((n : ℝ)+1) =
      ∑ i, (x i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ x,
      Fin.sum_univ_succ (fun i => (x i)^2)]
    simp only [contrast, scale, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    rw [show (n : ℝ)+2 = (n : ℝ)+1+1 by ring]
    linarith only [ih (fun i => x i.succ),
      mean_split (x 0) (∑ i : Fin (n+1), x i.succ) ((n : ℝ)+1) (by positivity)]

/-- For a family separated by at least one coordinate, all contrasts
smaller than one force all members to be equal. -/
theorem contrast_rigid {J : Type*} (n : ℕ) (x : Fin (n+1) → J → ℝ)
    (sep : ∀ a b, (∀ j, |x a j - x b j| < 1) → x a = x b)
    (small : ∀ i j, |contrast n (fun k => x k j) i| < 1) :
    ∀ a b, x a = x b := by
  induction n with
  | zero => exact fun a b => congrArg x (Fin.ext (show a.val = b.val by omega))
  | succ n ih =>
    have ht : ∀ a b : Fin (n+1), x a.succ = x b.succ := by
      apply ih (fun k => x k.succ) (fun a b => sep a.succ b.succ)
      intro i j
      simpa only [contrast, Fin.cons_succ] using small i.succ j
    have hz : x 0 = x (Fin.succ (0 : Fin (n+1))) := by
      apply sep
      intro j
      have h := small 0 j
      rw [contrast, Fin.cons_zero] at h
      have hh : (∑ i : Fin (n+1), x i.succ j) = ((n : ℝ)+1) * x (Fin.succ (0 : Fin (n+1))) j := by
        refine Eq.trans (sum_congr rfl fun i _ => congrFun (ht i 0) j) ?_
        simp
      rw [hh, mul_comm ((n : ℝ)+1), mul_div_cancel_right₀ _ (by positivity)] at h
      exact h
    have he (a : Fin (n+2)) : x a = x (Fin.succ (0 : Fin (n+1))) :=
      Fin.cases hz (fun i => ht i 0) a
    exact fun a b => (he a).trans (he b).symm

end Unity.HeightPacking
