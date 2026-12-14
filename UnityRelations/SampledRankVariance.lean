module

public import UnityRelations.SampledRankDefect
public import UnityRelations.SampledRankSum
public import UnityRelations.ProgressionVariance
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Apply the progression variance estimate to each entry of the
Gram matrix. The normalization of the rows makes its mean the identity. -/
noncomputable section
namespace Unity.SampledRank
open Unity.ProgressionVariance Finset

variable {m : ℕ} {ι : Type*} {v : ZMod m → ι → ℂ} {ρ : ℝ}

def component (v : ZMod m → ι → ℂ) (s t : ι) (n : ZMod m) : ℂ :=
  (m : ℂ) * (star (v n s) * v n t)

variable [NeZero m] [DecidableEq ι]

theorem component_avg (hi : Isotropic v) (s t : ι) :
    avg (component v s t) = if s = t then 1 else 0 := by
  unfold avg component
  rw [← mul_sum,hi s t,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne m : (m : ℂ) ≠ 0)]

theorem error_entry (hi : Isotropic v) (T j k : ℕ) (A B C : ZMod m) (s t : ι) :
    errorMatrix v T j k A B C s t =
      window (component v s t) T j k A B C - avg (component v s t) := by
  rw [component_avg hi,errorMatrix,err,gram,Fintype.sum_prod_type,window]
  simp only [component,square,← mul_sum,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

variable [Fintype ι]

theorem trace_eq (hi : Isotropic v) : ∑ n, sqNorm (v n) = (Fintype.card ι : ℝ) := by
  have h (s : ι) : ∑ n, ‖v n s‖^2 = (1 : ℝ) := by
    have hs := hi s s
    simp only [star_sq,← Complex.ofReal_sum,ite_true] at hs
    exact_mod_cast hs
  unfold sqNorm
  rw [sum_comm]
  simp [h]

omit [DecidableEq ι] in
theorem component_energy (v : ZMod m → ι → ℂ) :
    (∑ s, ∑ t, ∑ n, ‖component v s t n‖^2) =
      (m : ℝ)^2 * ∑ n, (sqNorm (v n))^2 := by
  calc
    _ = ∑ n, ∑ s, ∑ t, ‖component v s t n‖^2 := by
      symm
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      simp only [component,norm_mul,Complex.norm_natCast,norm_star,mul_pow,
        ← mul_sum,← sum_mul,sqNorm]
      rw [sq (∑ i, ‖v n i‖^2)]

theorem component_energy_le (hi : Isotropic v) (hr : RowBound v ρ) :
    (∑ s, ∑ t, ∑ n, ‖component v s t n‖^2) ≤
      4 * (m : ℝ) * ρ * (Fintype.card ι : ℝ)^2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hn (n : ZMod m) : (sqNorm (v n))^2 ≤
      4 * ρ * (Fintype.card ι : ℝ) / m * sqNorm (v n) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hr n) (sqNorm_nonneg _)
  rw [component_energy]
  have he := sum_le_sum (s := univ) (fun n _ => hn n)
  rw [← mul_sum,trace_eq hi] at he
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg (m : ℝ))).trans_eq ?_
  field_simp

theorem error_sum_le (hi : Isotropic v) (hr : RowBound v ρ) {T : ℕ} (hT : 0 < T)
    (j k : ℕ) :
    goodSum (fun A B C => frob (errorMatrix v T j k A B C)) ≤
      12 * (m : ℝ)^3 * ρ * (Fintype.card ι : ℝ)^2 / (T : ℝ)^2 := by
  let c := 3 / (T : ℝ)^2 * (m : ℝ)^2
  calc
    _ = ∑ s, ∑ t, goodSum (fun A B C =>
        ‖window (component v s t) T j k A B C - avg (component v s t)‖^2) := by
      simp only [frob,sqNorm,error_entry hi,goodSum_sum]
    _ ≤ ∑ s, ∑ t, c * ∑ n, ‖component v s t n‖^2 :=
      sum_le_sum fun s _ => sum_le_sum fun t _ => window_sum_le (component v s t) T j k hT
    _ = c * ∑ s, ∑ t, ∑ n, ‖component v s t n‖^2 := by simp only [mul_sum]
    _ ≤ c * (4 * (m : ℝ) * ρ * (Fintype.card ι : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (component_energy_le hi hr) (by unfold c; positivity)
    _ = _ := by unfold c; ring

end Unity.SampledRank
end
