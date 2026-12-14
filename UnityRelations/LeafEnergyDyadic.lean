module

public import UnityRelations.LeafEnergyDraw
public import UnityRelations.LeafEnergyPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selecting a scale with a small relative loss in collision probability. -/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Real
open scoped Classical

variable {α V : Type*} [Fintype α] [Nonempty α] [AddCommGroup V]

private theorem step {r : ℕ} {K : ℝ} (hr : 1 ≤ r) (hK : 0 < K)
    (a : ℕ → ℝ) (ha : a 0 ≤ 1) (hb : 1 ≤ K^r * a r) :
    ∃ j < r, a j ≤ K * a (j+1) := by
  by_contra! h
  have hstrict (j : ℕ) (hj : j < r) : K^(j+1) * a (j+1) < K^j * a j := by
    rw [pow_succ, mul_assoc]
    exact mul_lt_mul_of_pos_left (h j hj) (by positivity)
  have hle (j : ℕ) (hj : j ≤ r) : K^j * a j ≤ 1 := by
    induction j with
    | zero => simpa using ha
    | succ n ih => exact (hstrict n hj).le.trans (ih (by omega))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact (hstrict j (by omega)).not_ge (le_trans (hle j (by omega)) hb)

omit [Nonempty α] in
theorem collision_le_one (x : α → V) (q : ℕ) : collision x q ≤ 1 := by
  rw [collision_eq]
  apply div_le_one_of_le₀ (pairs_le _) (sq_nonneg _)

theorem double_step (x : α → V) {q : ℕ} {K : ℝ}
    (h : collision x q ≤ K * collision x (q+q)) :
    16 * (Fintype.card (Fin q → α) : ℝ)^2 * pairs (draw x q) ≤
      (16 * K) * pairs (two (draw x q)) := by
  rw [collision_eq, collision_eq, ← pairs_double, sample_card, sample_card,
    pow_add, ← sq] at h
  change (pairs (draw x q) : ℝ) / ((Fintype.card α : ℝ)^q)^2 ≤
    K * (pairs (two (draw x q)) / (((Fintype.card α : ℝ)^q)^2)^2) at h
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sample_card]
  field_simp at h
  linarith

theorem dyadic (x : α → V) {r : ℕ} {D : ℝ} (hr : 1 ≤ r)
    (h : exp (-D) ≤ collision x (2^r)) :
    ∃ q : ℕ, 0 < q ∧ 16 * (Fintype.card (Fin q → α) : ℝ)^2 * pairs (draw x q) ≤
      (16 * exp (D / r)) * pairs (two (draw x q)) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have he : 1 ≤ exp (D / r)^r * collision x (2^r) := by
    rw [← exp_nat_mul, show (r : ℝ) * (D / r) = D by field_simp]
    exact (show 1 = exp D * exp (-D) by rw [← exp_add]; simp).le.trans
      (mul_le_mul_of_nonneg_left h (exp_pos D).le)
  obtain ⟨j, _, hj⟩ := step hr (exp_pos _) (fun i => collision x (2^i))
    (collision_le_one _ _) he
  refine ⟨2^j, by positivity, double_step x ?_⟩
  simpa [pow_succ, mul_two] using hj

end Unity.LeafEnergy
end
