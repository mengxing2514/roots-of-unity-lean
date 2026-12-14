module

public import UnityRelations.HeightUpperKernel
public import UnityRelations.AxisEstimatesBasic

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Harmonic

open Unity.Correlation Finset
open scoped Classical

/-- K controls the peak. The label interval extends from K²H + 1
through 3 K³H². -/
structure Band where
  H : ℕ
  K : ℕ
  hH : 1 ≤ H
  hK : 6 ≤ K

namespace Band

variable (b : Band)

def L := b.K ^ 2 * b.H

def N := b.K * b.H * b.L

def U := 3 * b.N

theorem Kpos : 0 < b.K := by have := b.hK; omega

theorem Hpos : 0 < b.H := b.hH

theorem Lgt : 1 < b.L := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left b.hK 2) b.hH
  unfold L
  omega

theorem Lpos : 0 < b.L := by have := b.Lgt; omega

theorem LltN : b.L < b.N := by
  have h : 1 < b.K * b.H := by have := Nat.mul_le_mul b.hK b.hH; omega
  simpa only [one_mul, N] using Nat.mul_lt_mul_of_pos_right h b.Lpos

theorem Npos : 0 < b.N := b.Lpos.trans b.LltN

theorem LltU : b.L < b.U := by unfold U; have := b.LltN; omega

theorem Lsq : b.L ^ 2 = b.K * b.N := by unfold N L; ring

theorem Ule : 2 * b.U ≤ b.L ^ 2 := by
  rw [b.Lsq, U, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ b.hK

def M : Model := model b.U b.Lgt.le

theorem half (i : Label b.L b.U) : b.M.t i ≤ 1/2 := by
  change param (i : Label b.L b.U) ≤ 1/2
  rw [param, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact_mod_cast (show 2 ≤ (i : Label b.L b.U).val from
    (show 2 ≤ b.L from b.Lgt).trans (label_gt i).le)

theorem generated : AddSubgroup.closure (Set.range (a (L := b.L) (U := b.U))) = ⊤ := by
  have hN := b.Npos
  have hL := b.LltN
  have h (j : ℕ) (hj : b.L < j) (hu : j ≤ b.U) :
      (j : ℤ) ∈ AddSubgroup.closure (Set.range (a (L := b.L) (U := b.U))) := by
    exact AddSubgroup.subset_closure ⟨(⟨j, mem_Ioc.mpr ⟨hj, hu⟩⟩ : Label b.L b.U), rfl⟩
  have h₁ := h (b.L + 1) (by omega) (by unfold U; omega)
  have h₂ := h (b.L + 2) (by omega) (by unfold U; omega)
  have h1 : (1 : ℤ) ∈ AddSubgroup.closure (Set.range (a (L := b.L) (U := b.U))) := by
    have hsub := (AddSubgroup.closure (Set.range (a (L := b.L) (U := b.U)))).sub_mem h₂ h₁
    rw [show ((b.L + 2 : ℕ) : ℤ) - ((b.L + 1 : ℕ) : ℤ) = 1 by omega] at hsub
    exact hsub
  apply top_unique
  intro z _
  simpa using (AddSubgroup.closure (Set.range (a (L := b.L) (U := b.U)))).zsmul_mem h1 (z : ℤ)

theorem sum_le : (∑ i, b.M.t i) ≤ Real.log ((b.U : ℝ) / b.L) := by
  change (∑ i : Label b.L b.U, param i) ≤ _
  rw [← telescope b.Lgt.le b.LltU.le,
    Real.log_prod (fun i _ => inv_ne_zero (sub_pos.mpr (param_lt b.Lgt.le i)).ne')]
  apply sum_le_sum
  intro i _
  rw [Real.log_inv]
  linarith only [Real.log_le_sub_one_of_pos (sub_pos.mpr (param_lt b.Lgt.le i))]

theorem Udiv : (b.U : ℝ) / b.L = 3 * b.K * b.H := by
  have hl : (0 : ℝ) < b.L := by exact_mod_cast b.Lpos
  rw [U, N]
  push_cast
  field_simp

theorem raw_mul (j : ℕ) :
    F b.M.a b.M.t 0 * b.M.f (j : ℤ) = F b.M.a b.M.t (j : ℤ) := by
  exact mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (one_le_F_zero _ b.M.t_nonneg b.M.t_lt_one)))

theorem peak (x : ℤ) (hx : x ≠ 0) : b.M.f x ≤ 6 / (b.K : ℝ) := by
  have hF : 1 ≤ F b.M.a b.M.t 0 := one_le_F_zero _ b.M.t_nonneg b.M.t_lt_one
  have hf : b.M.f x ≤ F b.M.a b.M.t x :=
    div_le_self (F_nonneg _ b.M.t_nonneg _) hF
  have hn : 0 < (x : ℤ).natAbs := Int.natAbs_pos.mpr hx
  have he : F b.M.a b.M.t x = F b.M.a b.M.t ((x : ℤ).natAbs : ℤ) := by
    change F (a (L := b.L) (U := b.U)) param (x : ℤ) =
      F a param ((x : ℤ).natAbs : ℤ)
    rw [Int.natCast_natAbs]
    rcases le_total 0 (x : ℤ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, F_neg]
  refine hf.trans (he.le.trans ((F_upper b.Lgt b.LltU.le b.Ule hn).trans ?_))
  have hl : (0 : ℝ) < b.L := by exact_mod_cast b.Lpos
  have hk : (0 : ℝ) < b.K := by exact_mod_cast b.Kpos
  have hs : (b.L : ℝ)^2 = b.K * b.N := by exact_mod_cast b.Lsq
  rw [U, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  nlinarith only [hs]

end Band

end Unity.HeightUpper.Harmonic
end
