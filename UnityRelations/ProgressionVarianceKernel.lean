module

public import UnityRelations.ProgressionVarianceFourier
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.OrderOfElement

/-! An incomplete period of a cyclic Fourier kernel. The same argument
handles all nonzero frequencies, whether or not their order exceeds T. -/

@[expose] public section
noncomputable section

open Finset

namespace Unity.ProgressionVariance

variable {m : ℕ} [NeZero m]

def kernel (r : ZMod m) (n : ℕ) (B : ZMod m) : ℂ :=
  ∑ j : Fin n, ψ (r*B) ^ j.val

def energy (r : ZMod m) (n : ℕ) (B : ZMod m) : ℝ := ‖kernel r n B‖^2

theorem energy_nonneg (r : ZMod m) (n : ℕ) (B : ZMod m) :
    0 ≤ energy r n B := sq_nonneg _

theorem kernel_orthogonality (r : ZMod m) (n : ℕ) (hn : n ≤ addOrderOf r) :
    ∑ B, energy r n B = (m : ℝ) * n := by
  let freq (j : Fin n) := j.val • r
  have hi : Function.Injective freq := by
    intro i j h
    apply Fin.ext
    exact nsmul_injOn_Iio_addOrderOf (i.isLt.trans_le hn) (j.isLt.trans_le hn) h
  have hu := orthogonal_energy freq hi (fun _ => 1)
  have eq (i : Fin n) (x : ZMod m) : ψ (freq i * x) = ψ (r*x)^i.val := by
    unfold freq
    rw [nsmul_eq_mul, mul_assoc, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simpa only [energy, kernel, one_mul, eq, norm_one, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hu

theorem energy_zero {r B : ZMod m} (h : r*B = 0) (T : ℕ) :
    energy r T B = (T : ℝ)^2 := by
  simp [energy, kernel, h]

theorem kernel_residue {r B : ZMod m} (h : r*B ≠ 0) (T : ℕ) :
    kernel r T B = kernel r (T % addOrderOf r) B := by
  have hne : ψ (r*B) - 1 ≠ 0 := sub_ne_zero.mpr ((ψ_eq_one _).not.mpr h)
  have hp : ψ (r*B) ^ addOrderOf r = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, ← smul_mul_assoc, addOrderOf_nsmul_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]
  apply mul_right_cancel₀ hne
  rw [kernel, kernel, Fin.sum_univ_eq_sum_range (fun i => ψ (r*B)^i),
    Fin.sum_univ_eq_sum_range (fun i => ψ (r*B)^i), geom_sum_mul, geom_sum_mul,
    pow_eq_pow_mod T hp]

theorem energy_residue {r B : ZMod m} (h : r*B ≠ 0) (T : ℕ) :
    energy r T B = energy r (T % addOrderOf r) B := by
  rw [energy, kernel_residue h, energy]

omit [NeZero m] in
theorem Good.not_both {r B C : ZMod m} (good : Good B C) (hr : r ≠ 0)
    (hb : r*B = 0) : r*C ≠ 0 := by
  rintro hc
  obtain ⟨u, v, h⟩ := good
  apply hr
  calc
    _ = r * (u*B + v*C) := by rw [h, mul_one]
    _ = u * (r*B) + v * (r*C) := by ring
    _ = _ := by rw [hb, hc, mul_zero, mul_zero, add_zero]

/-- A good pair cannot have both phases equal to one. Each surviving
full constant sum is charged to a complete period on that axis. -/
theorem kernel_pair_le {r : ZMod m} (hr : r ≠ 0) (T : ℕ) (B C : ZMod m) :
    let l := addOrderOf r
    let n := T % l
    (l : ℝ)^2 * (if Good B C then energy r T B * energy r T C else 0) ≤
      (l : ℝ)^2 * (energy r n B * energy r n C) +
      (T : ℝ)^2 * (energy r l B * energy r n C + energy r n B * energy r l C) := by
  let l := addOrderOf r
  let n := T % l
  have h₁ : 0 ≤ (l : ℝ)^2 * (energy r n B * energy r n C) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (energy_nonneg _ _ _) (energy_nonneg _ _ _))
  have h₂ : 0 ≤ (T : ℝ)^2 * (energy r l B * energy r n C) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (energy_nonneg _ _ _) (energy_nonneg _ _ _))
  have h₃ : 0 ≤ (T : ℝ)^2 * (energy r n B * energy r l C) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (energy_nonneg _ _ _) (energy_nonneg _ _ _))
  dsimp only
  rw [mul_add ((T : ℝ)^2)]
  by_cases h : Good B C
  · rw [ite_eq_left h]
    by_cases hb : r*B = 0
    · have hc := h.not_both hr hb
      rw [energy_zero hb T, energy_residue hc T, energy_zero hb (addOrderOf r)]
      linarith only [h₁, h₃]
    by_cases hc : r*C = 0
    · rw [energy_zero hc T, energy_residue hb T, energy_zero hc (addOrderOf r)]
      linarith only [h₁, h₂]
    rw [energy_residue hb T, energy_residue hc T]
    exact le_add_of_nonneg_right (add_nonneg h₂ h₃)
  · rw [ite_eq_right h, mul_zero]
    exact add_nonneg h₁ (add_nonneg h₂ h₃)

end Unity.ProgressionVariance
