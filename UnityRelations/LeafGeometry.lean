module

public import UnityRelations.LeafGeometryBudget
public import UnityRelations.LeafGeometryCount
public import UnityRelations.RoughRowBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Exponential count for one weighted sum of low rows -/

@[expose] public section
namespace Unity.LeafGeometry
open Real QL.ReverseMinkowski
open scoped Classical

/-- At high primes above P^20, a fixed weighted sum has only exponentially
many row vectors with squared coefficient norm at most P^6 times the mass. -/
theorem bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ P₀ : ℕ, ∀ P ≥ P₀, Bound C P := by
  obtain ⟨c,hc,hstable⟩ := RoughRowBudget.absolute_mixed
  obtain ⟨P₀,hP₀⟩ := choose_scale c hc
  have hG := RoughRowCounting.rankGaussian_nonneg
  refine ⟨π + rankGaussianConstant,add_nonneg Real.pi_pos.le hG,P₀,?_⟩
  intro P hP ι _ n d m _ hn hd hco hh hl g hgi hg A z hz hE
  obtain ⟨h₂,hscale,hdim⟩ := hP₀ P hP
  have h₁ : (1 : ℝ) ≤ P := by linarith
  have hp : (0 : ℝ) < P := by linarith
  have hhigh (p : ℕ) (h : p ∈ n.primeFactors) : p.Prime ∧ (P : ℝ)*P^10 < (p : ℝ) := by
    refine ⟨Nat.prime_of_mem_primeFactors h,?_⟩
    have h₀ : (P : ℝ)^20 < (p : ℝ) := by exact_mod_cast hh p h
    rw [← pow_succ']
    exact lt_of_le_of_lt (pow_le_pow_right₀ h₁ (by decide : 11 ≤ 20)) h₀
  have hlow (p : ℕ) (h : p ∈ d.primeFactors) : p.Prime ∧ (p : ℝ) ≤ P :=
    ⟨Nat.prime_of_mem_primeFactors h,Nat.cast_le.mpr (hl p h)⟩
  obtain ⟨F,hF⟩ := prepare hn hd g hgi hg A z hz ((P : ℝ)^6*m) hE
  have h := F.count hd hco (by positivity) (by positivity) hscale
    (hstable P P h₂ h₁ n.primeFactors d.primeFactors hhigh hlow)
  rw [Fintype.card_coe,hF] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  exact budget hp hG (Nat.cast_nonneg m) (Nat.cast_nonneg (Fintype.card ι))
    (hdim d (Nat.pos_of_ne_zero hd.ne_zero) (low_order hd hl))

end Unity.LeafGeometry
