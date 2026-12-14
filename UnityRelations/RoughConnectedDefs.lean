module

public import UnityRelations.FieldAxesDegree
public import Mathlib.Algebra.Module.Submodule.Union

/-! Coprime coordinates and rational connectivity for the length cutoff. -/

@[expose] public section
noncomputable section

namespace Unity.RoughConnected
open Finset Submodule Module

def rank (S : Finset ℂ) : ℕ := finrank ℚ (span ℚ (S : Set ℂ))

def Connected (S : Finset ℂ) : Prop :=
  S.Nonempty ∧ (S.card = 1 ∨ ∃ b : ℂ → ℚ, (∀ x ∈ S, b x ≠ 0) ∧
    (∑ x ∈ S, (b x : ℂ) * x) = 0 ∧
    ∀ T : Finset ℂ, T ⊆ S → T.Nonempty → T ≠ S → (∑ x ∈ T, (b x : ℂ) * x) ≠ 0)

def exponent (n d : ℕ) : ℕ :=
  if h : n.Coprime d then (Nat.chineseRemainder h 1 0).val else 0

/-- Retain the factor of order dividing `n`, killing the factor of order
dividing `d`. -/
def proj (n d : ℕ) (z : ℂ) : ℂ := z ^ exponent n d

variable {n d : ℕ} {x y z : ℂ}

theorem exponent_mod (hc : n.Coprime d) :
    exponent n d ≡ 1 [MOD n] ∧ exponent n d ≡ 0 [MOD d] := by
  rw [exponent, dite_eq_left hc]
  exact (Nat.chineseRemainder hc 1 0).property

@[simp] theorem proj_one (n d : ℕ) : proj n d 1 = 1 := one_pow _

theorem proj_mul (n d : ℕ) (x y : ℂ) : proj n d (x * y) = proj n d x * proj n d y :=
  mul_pow _ _ _

theorem proj_div (n d : ℕ) (x y : ℂ) : proj n d (x / y) = proj n d x / proj n d y :=
  div_pow _ _ _

theorem proj_pow (hc : n.Coprime d) (hz : z ^ (n * d) = 1) : proj n d z ^ n = 1 := by
  obtain ⟨l, hl⟩ := Nat.modEq_zero_iff_dvd.mp (exponent_mod hc).2
  rw [proj, hl, pow_right_comm, ← pow_mul, ← Nat.mul_assoc, pow_mul, hz, one_pow]

theorem proj_pow_right (hc : n.Coprime d) (hz : z ^ (n * d) = 1) : proj d n z ^ d = 1 :=
  proj_pow hc.symm (by rwa [Nat.mul_comm])

theorem proj_mul_proj (hc : n.Coprime d) (hz : z ^ (n * d) = 1) :
    proj n d z * proj d n z = z := by
  have ha := exponent_mod hc
  have hb := exponent_mod hc.symm
  have he : exponent n d + exponent d n ≡ 1 [MOD n * d] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    exact ⟨by simpa using ha.1.add hb.2, by simpa using ha.2.add hb.1⟩
  rw [proj, proj, ← pow_add, pow_eq_pow_of_modEq he hz, pow_one]

theorem proj_self (hc : n.Coprime d) (hx : x ^ n = 1) : proj n d x = x := by
  rw [proj, pow_eq_pow_of_modEq (exponent_mod hc).1 hx, pow_one]

theorem proj_kill (hc : n.Coprime d) (hy : y ^ d = 1) : proj n d y = 1 := by
  rw [proj, pow_eq_pow_of_modEq (exponent_mod hc).2 hy, pow_zero]

theorem proj_of_mul (hc : n.Coprime d) (hx : x ^ n = 1) (hy : y ^ d = 1) :
    proj n d (x * y) = x := by
  rw [proj_mul, proj_self hc hx, proj_kill hc hy, mul_one]

theorem proj_of_mul_right (hc : n.Coprime d) (hx : x ^ n = 1) (hy : y ^ d = 1) :
    proj d n (x * y) = y := by
  rw [mul_comm, proj_of_mul hc.symm hy hx]

end Unity.RoughConnected
