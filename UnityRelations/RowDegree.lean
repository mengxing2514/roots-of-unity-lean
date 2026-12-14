module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! The row degree estimate. Rising factorials absorb the ratio between
the ambient parameter count and the row size, with no asymptotic estimates. -/

@[expose] public section
noncomputable section

namespace Unity.RowDegree

theorem power_budget (R u : ℕ) (hu : u ≤ R) :
    (R : ℝ)^u ≤ (u.factorial : ℝ) * 4^R := by
  have h : R^u ≤ u.factorial * 4^R := by
    refine (Nat.pow_succ_le_ascFactorial R u).trans ?_
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    apply Nat.mul_le_mul_left
    refine (Nat.choose_le_two_pow _ _).trans ?_
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

theorem factorial_pair (u : ℕ) :
    (u.factorial : ℝ)^2 ≤ ((2*u).factorial : ℝ) := by
  have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add u u)
  rw [two_mul, sq]
  exact_mod_cast h

theorem square_degree (R u : ℕ) (ρ : ℝ) (hu : 1 ≤ u) (huR : u ≤ R) (hρ : 1 ≤ ρ) :
    let T := ⌈Real.sqrt (ρ * (R : ℝ))⌉₊
    let D := 20 * (20000 * R * T)
    ((D + 2*u : ℕ) : ℝ)^2 ≤ (800002 : ℝ)^2 * ρ * (R : ℝ)^3 := by
  let s := Real.sqrt (ρ * (R : ℝ))
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast hu.trans huR
  have hp : 1 ≤ ρ * (R : ℝ) := one_le_mul_of_one_le_of_one_le hρ hR
  have he : s^2 = ρ * (R : ℝ) := Real.sq_sqrt (by linarith)
  have hs : 1 ≤ s := by
    have hpos : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith only [hpos, hp, he]
  have ht : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s by linarith)]
  have hx : (u : ℝ) ≤ R := by exact_mod_cast huR
  have hlin : ((20 * (20000 * R * ⌈s⌉₊) + 2*u : ℕ) : ℝ) ≤ 800002 * (R : ℝ) * s := by
    push_cast
    linarith only [hx, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg R)]
  refine (pow_le_pow_left₀ (by positivity) hlin 2).trans_eq ?_
  rw [mul_pow, he]
  ring

theorem choose_bound (R u n : ℕ) (ρ : ℝ) (hu : 1 ≤ u) (huR : u ≤ R) (hρ : 1 ≤ ρ)
    (he : (n : ℝ)^2 ≤ (800002 : ℝ)^2 * ρ * (R : ℝ)^3) :
    (8 : ℝ) * (n.choose (2*u) : ℝ) ≤ (u.factorial : ℝ) *
      (8 * 800002^2 * 4^3 : ℝ)^R * ρ^u := by
  have hpos : 0 < ρ := by linarith
  have hR := hu.trans huR
  have h8 : (8 : ℝ) ≤ 8^R := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hR
  have hlarge : ((800002 : ℝ)^2)^u ≤ ((800002 : ℝ)^2)^R :=
    pow_le_pow_right₀ (by norm_num) huR
  refine (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div (α := ℝ) (2*u) n)
    (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < (2*u).factorial)]
  calc
    _ = 8 * ((n : ℝ)^2)^u := by rw [pow_mul]
    _ ≤ 8 * ((800002 : ℝ)^2 * ρ * (R : ℝ)^3)^u := by gcongr
    _ = 8 * (((800002 : ℝ)^2)^u * ρ^u * ((R : ℝ)^u)^3) := by
      rw [mul_pow, mul_pow, ← pow_mul (R : ℝ), Nat.mul_comm 3 u, pow_mul]
    _ ≤ 8^R * (((800002 : ℝ)^2)^R * ρ^u * ((u.factorial : ℝ) * 4^R)^3) := by
      have hb := power_budget R u huR
      gcongr
    _ = (u.factorial : ℝ) * (8 * 800002^2 * 4^3 : ℝ)^R * ρ^u *
        (u.factorial : ℝ)^2 := by
      rw [mul_pow _ _ R, mul_pow _ _ R, ← pow_mul (4 : ℝ), Nat.mul_comm 3 R, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_pair u) (by positivity)

/-- Uniform conversion of the row polynomial degree to a factorial bound. -/
theorem bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (b u : ℕ) (ρ : ℝ), 1 ≤ u → 1 ≤ ρ →
    let R := b + u
    let T := ⌈Real.sqrt (ρ * (R : ℝ))⌉₊
    let D := 20 * (20000 * R * T)
    (8 : ℝ) * ((D + 2*u).choose (2*u) : ℝ) ≤ u.factorial * C^(b+u) * ρ^u := by
  refine ⟨8 * 800002^2 * 4^3, by norm_num, ?_⟩
  intro b u ρ hu hρ
  exact choose_bound (b+u) u _ ρ hu (by omega) hρ (square_degree (b+u) u ρ hu (by omega) hρ)

end Unity.RowDegree
