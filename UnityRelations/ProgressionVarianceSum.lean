module

public import UnityRelations.ProgressionVarianceKernel
public import Mathlib.Tactic.GCongr

/-! Averaging the pair of Fourier kernels over the generating pairs. -/

@[expose] public section
noncomputable section

open Finset

namespace Unity.ProgressionVariance

variable {m : ℕ} [NeZero m]

def mass (r : ZMod m) (a b : ℕ) : ℝ :=
  ∑ B, ∑ C, energy r a B * energy r b C

theorem mass_formula (r : ZMod m) (a b : ℕ) (ha : a ≤ addOrderOf r) (hb : b ≤ addOrderOf r) :
    mass r a b = (m : ℝ)^2 * a * b := by
  rw [mass, ← Finset.sum_mul_sum, kernel_orthogonality _ _ ha, kernel_orthogonality _ _ hb]
  ring

/-- The zero phase on both axes is excluded. On each other pair replace
each nonconstant sum by its residue and evaluate the shortened kernels
by orthogonality. -/
theorem kernel_sum_le {r : ZMod m} (hr : r ≠ 0) (T : ℕ) :
    (∑ B, ∑ C, if Good B C then energy r T B * energy r T C else 0) ≤
      3 * (m : ℝ)^2 * (T : ℝ)^2 := by
  let l := addOrderOf r
  let n := T % l
  have hl : 0 < l := addOrderOf_pos _
  have hn : n ≤ l := (Nat.mod_lt T hl).le
  have h₁ : (n : ℝ) ≤ l := by exact_mod_cast hn
  have h₂ : (n : ℝ) ≤ T := by exact_mod_cast Nat.mod_le T l
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl')
  calc
    _ = ∑ B, ∑ C, (l : ℝ)^2 * (if Good B C then energy r T B * energy r T C else 0) := by
      simp only [mul_sum]
    _ ≤ ∑ B, ∑ C, ((l : ℝ)^2 * (energy r n B * energy r n C) +
        (T : ℝ)^2 * (energy r l B * energy r n C + energy r n B * energy r l C)) :=
      sum_le_sum fun B _ => sum_le_sum fun C _ => kernel_pair_le hr T B C
    _ = (l : ℝ)^2 * mass r n n + (T : ℝ)^2 * (mass r l n + mass r n l) := by
      simp only [mass, mul_sum, mul_add, sum_add_distrib]
    _ ≤ (l : ℝ)^2 * ((m : ℝ)^2 * T * T) +
        (T : ℝ)^2 * ((m : ℝ)^2 * l * l + (m : ℝ)^2 * l * l) := by
      rw [mass_formula _ _ _ hn hn, mass_formula _ _ _ le_rfl hn, mass_formula _ _ _ hn le_rfl]
      gcongr
    _ = _ := by ring

end Unity.ProgressionVariance
