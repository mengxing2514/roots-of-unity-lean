module

public import UnityRelations.HeightTailFibres
public import UnityRelations.HeightTailScale
public import UnityRelations.HeightSupport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Height estimate for normalized integer relations

A cutoff chosen solely from the height works for all lengths. At or
below this cutoff one row suffices. For longer tuples the support
estimate and the projected rows supply the bound.
-/

@[expose] public section
noncomputable section
namespace Unity.HeightTail
open Unity.Variable Unity.HeightSupport

theorem upper (h : Uniform) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ H : ℕ, 1 ≤ H →
      ((Bounded H N).ncard : ℝ) ≤ ((N-1).factorial : ℝ) *
        (C * Real.log (2 * (H : ℝ))) ^ (N-1) := by
  obtain ⟨K, hK, r₀, ht⟩ := h
  obtain ⟨C, hC, hs⟩ := support_bound
  obtain ⟨B, hB, hsmall⟩ := small
  let A := (8 * (C : ℝ))^2 * K
  let D := max B A
  have hD : 0 < D := (zero_lt_one.trans_le hB).trans_le (le_max_left B A)
  refine ⟨D * ((r₀+2+C : ℕ) : ℝ), by positivity, ?_⟩
  intro N hN H hH
  obtain ⟨r, hr, h2, hHP, hP, hlog⟩ := scale r₀ C H hC hH
  let P : ℕ := 2^r
  have hl : 0 ≤ Real.log (2 * (P : ℝ)) := by
    apply Real.log_nonneg
    have h : (2 : ℝ) ≤ P := by exact_mod_cast h2
    linarith
  have extend (X : ℝ) (hx : 0 ≤ X) (hxd : X ≤ D)
      (hb : ((Bounded H N).ncard : ℝ) ≤ ((N-1).factorial : ℝ) *
        (X * Real.log (2 * (P : ℝ))) ^ (N-1)) :
      ((Bounded H N).ncard : ℝ) ≤ ((N-1).factorial : ℝ) *
        (D * ((r₀+2+C : ℕ) : ℝ) * Real.log (2 * (H : ℝ))) ^ (N-1) := by
    refine hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hx hl) ?_ _) (Nat.cast_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul hxd hlog hl hD.le
  rcases le_or_gt N P with hn | hn
  · exact extend B (zero_le_one.trans hB) (le_max_left _ _) (hsmall H P N hN hn)
  have hk := zero_le_one.trans hK
  apply extend A (by dsimp [A]; positivity) (le_max_right _ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have hf := HeightLower.bounded_finite H (k+1)
  have hsub : (hf.toFinset : Set (Fin (k+1) → ℂ)) ⊆ Bounded H (k+1) :=
    fun _ hz => hf.mem_toFinset.mp hz
  rw [Set.ncard_eq_toFinset_card _ hf, Nat.succ_sub_one]
  exact large hC hK h2 hHP (Nat.le_of_lt_succ hn) (ht r hr H _ hH hHP hN)
    hf.toFinset hsub (hs H P _ hH hP (Nat.succ_pos _) hf.toFinset hsub)

end Unity.HeightTail
