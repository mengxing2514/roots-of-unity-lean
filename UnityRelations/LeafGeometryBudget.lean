module

public import UnityRelations.PrimeProductsBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Gaussian estimate at the scale P cubed -/

@[expose] public section
namespace Unity.LeafGeometry
open Real

theorem low_order {d P : ℕ} (hd : Squarefree d) (hl : ∀ p ∈ d.primeFactors, p ≤ P) :
    Real.log (d : ℝ) ≤ 3 * P := by
  have h := PrimeProducts.prime_prod_log_le (N := P) (s := d.primeFactors)
    (fun p hp => Nat.mem_primesLE.mpr ⟨hl p hp,Nat.prime_of_mem_primeFactors hp⟩)
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))]) (Nat.cast_nonneg _))

theorem choose_scale (c : ℝ) (hc : 0 < c) :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
      2 ≤ (P : ℝ) ∧ (P : ℝ)^3 ≤ c*(P : ℝ)^5 ∧
      ∀ d : ℕ, 0 < d → Real.log (d : ℝ) ≤ 3 * P →
      (d : ℝ)*Real.exp (-π*(c*(P : ℝ)^5)^2/(200*((P : ℝ)^3)^2)) ≤ 1 := by
  let g := π*c^2/200
  have hg : 0 < g := by dsimp [g]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (max 2 (max (1/c) (3/g)))
  refine ⟨N,fun P hP => ?_⟩
  let x : ℝ := P
  have h : max 2 (max (1/c) (3/g)) ≤ x := hN.trans (Nat.cast_le.mpr hP)
  have h₂ : 2 ≤ x := (le_max_left _ _).trans h
  have h₁ : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have hh := (le_max_right _ _).trans h
  have hl : 1/c ≤ x := (le_max_left _ _).trans hh
  have hu : 3/g ≤ x := (le_max_right _ _).trans hh
  refine ⟨h₂,?_,?_⟩
  · have hcx : 1 ≤ c * x^2 := (div_le_iff₀ hc).mp
      (hl.trans (le_self_pow₀ h₁ (by decide : 2 ≠ 0))) |>.trans_eq (mul_comm _ _)
    change x^3 ≤ c*x^5
    calc
      _ ≤ c*x^2*x^3 := le_mul_of_one_le_left (by positivity) hcx
      _ = _ := by ring
  · intro d hd hlog
    have hdx : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have h₃ : 3 ≤ x^3*g := (div_le_iff₀ hg).mp
      (hu.trans (le_self_pow₀ h₁ (by decide : 3 ≠ 0)))
    have he : -π*(c*x^5)^2/(200*(x^3)^2) = -(x^3*g*x) := by
      dsimp [g]
      field_simp
    change (d : ℝ)*Real.exp (-π*(c*x^5)^2/(200*(x^3)^2)) ≤ 1
    rw [he,← Real.exp_log hdx,← Real.exp_add,Real.exp_le_one_iff]
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (hlog.trans (mul_le_mul_of_nonneg_right h₃ hx.le))

theorem budget {x G m r d A : ℝ} (hx : 0 < x) (hG : 0 ≤ G)
    (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hd : d*Real.exp (-π*A^2/(200*(x^3)^2)) ≤ 1) :
    π*(x^6*m)/(x^3)^2 + G*(r*d)*Real.exp (-π*A^2/(200*(x^3)^2)) ≤
      (π+G)*(m+r) := by
  have hfirst : π*(x^6*m)/(x^3)^2 = π*m := by field_simp
  rw [hfirst]
  calc
    _ = π*m + (G*r)*(d*Real.exp (-π*A^2/(200*(x^3)^2))) := by ring
    _ ≤ π*m + G*r := add_le_add le_rfl
      (mul_le_of_le_one_right (by positivity) hd)
    _ ≤ _ := by nlinarith only [mul_nonneg hG hm,mul_nonneg Real.pi_pos.le hr]

end Unity.LeafGeometry
