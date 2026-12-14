module

public import UnityRelations.ProgressionVarianceDefs
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Finite Fourier inversion and Parseval, including a version indexed by
any list of distinct frequencies. -/

@[expose] public section
noncomputable section

open Finset
open scoped ComplexConjugate

namespace Unity.ProgressionVariance

variable {m : ℕ} [NeZero m]

def ψ : AddChar (ZMod m) ℂ :=
  AddChar.zmodChar m (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).pow_eq_one

theorem primitive : (ψ (m := m)).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root m (Complex.isPrimitiveRoot_exp m (NeZero.ne m))

theorem ψ_eq_one (x : ZMod m) : ψ x = 1 ↔ x = 0 :=
  AddChar.IsPrimitive.zmod_char_eq_one_iff m primitive x

theorem ψ_conj (x : ZMod m) : conj (ψ x) = ψ (-x) :=
  AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos m)
    (φ := ψ) x

theorem ψ_norm (x : ZMod m) : ‖ψ x‖ = 1 := by
  have hc : 0 < ringChar (ZMod m) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos m
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (ψ.val_mem_rootsOfUnity x hc)

theorem ψ_sum (r : ZMod m) :
    ∑ x, ψ (r*x) = if r = 0 then (m : ℂ) else 0 := by
  by_cases hr : r = 0
  · simp [hr, ZMod.card]
  · rw [ite_eq_right hr]
    exact AddChar.sum_eq_zero_of_ne_one (primitive hr)

theorem ψ_orthogonal (r s : ZMod m) :
    ∑ x, ψ (r*x) * conj (ψ (s*x)) = if r = s then (m : ℂ) else 0 := by
  simp only [ψ_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, ψ_sum,
    sub_eq_zero]

theorem norm_sq_cast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem orthogonal_energy {ι : Type*} [Fintype ι] (r : ι → ZMod m)
    (inj : Function.Injective r) (c : ι → ℂ) :
    ∑ x, ‖∑ i, c i * ψ (r i * x)‖^2 = (m : ℝ) * ∑ i, ‖c i‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, norm_sq_cast]
  calc
    _ = ∑ x, ∑ i, ∑ j,
        c i * conj (c j) * (ψ (r i * x) * conj (ψ (r j * x))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [map_mul (starRingEnd ℂ)]; ring
    _ = ∑ i, ∑ j, c i * conj (c j) * ∑ x, ψ (r i * x) * conj (ψ (r j * x)) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    _ = _ := by
      simp only [ψ_orthogonal, inj.eq_iff, mul_ite, mul_zero, sum_ite_eq, mem_univ,
        ite_true, ← sum_mul]
      ring

def coefficient (f : ZMod m → ℂ) (r : ZMod m) : ℂ :=
  (∑ x, f x * ψ (-(r*x))) / (m : ℂ)

theorem coefficient_zero (f : ZMod m → ℂ) : coefficient f 0 = avg f := by
  simp [coefficient, avg]

theorem inversion (f : ZMod m → ℂ) (x : ZMod m) :
    (∑ r, coefficient f r * ψ (r*x)) = f x := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  calc
    _ = (∑ r, ∑ a, f a * ψ ((x-a)*r)) / (m : ℂ) := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      rw [coefficient, div_mul_eq_mul_div, sum_mul]
      apply congrArg (fun z : ℂ => z / (m : ℂ))
      refine sum_congr rfl fun a _ => ?_
      rw [mul_assoc, ← AddChar.map_add_eq_mul, show -(r*a) + r*x = (x-a)*r by ring]
    _ = (∑ a, f a * ∑ r, ψ ((x-a)*r)) / (m : ℂ) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = f x := by
      simp only [ψ_sum, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ,
        ite_true, mul_div_cancel_right₀ _ hm]

theorem coefficient_energy (f : ZMod m → ℂ) :
    ∑ x, ‖f x‖^2 = (m : ℝ) * ∑ r, ‖coefficient f r‖^2 := by
  simpa only [id_eq, inversion] using
    orthogonal_energy (m := m) id Function.injective_id (coefficient f)

end Unity.ProgressionVariance
