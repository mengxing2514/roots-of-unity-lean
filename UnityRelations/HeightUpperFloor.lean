module

public import UnityRelations.HeightUpperBand

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Harmonic

open Unity.Correlation Finset
open scoped Classical

/-- Positive coefficient cost. On nonzero integers this agrees with
the ceiling of the absolute value divided by H. -/
def depth (H : ℕ) (z : ℤ) : ℕ := (z.natAbs - 1) / H + 1

theorem depth_pos (H : ℕ) (z : ℤ) : 0 < depth H z := Nat.succ_pos _

theorem depth_mul {H : ℕ} (hh : 0 < H) (z : ℤ) : z.natAbs ≤ H * depth H z := by
  unfold depth
  have h := Nat.mod_lt (z.natAbs - 1) hh
  have := Nat.mod_add_div (z.natAbs - 1) H
  rw [Nat.mul_add, Nat.mul_one]
  omega

def rate (K : ℕ) : ℝ := Real.exp (-6) / (18 * K)

theorem rate_pos {K : ℕ} (hk : 0 < K) : 0 < rate K := by unfold rate; positivity

theorem rate_le_one {K : ℕ} (hk : 0 < K) : rate K ≤ 1 := by
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hk
  unfold rate
  rw [div_le_iff₀ (by positivity)]
  linarith only [h, Real.exp_le_one_iff.mpr (by norm_num : (-6 : ℝ) ≤ 0)]

namespace Band

variable (b : Band)

theorem scale_bound : (b.H : ℝ) * Real.log (b.N : ℝ) ≤ 6 * b.N := by
  have hh : (1 : ℝ) ≤ b.H := by exact_mod_cast b.hH
  have hk : (6 : ℝ) ≤ b.K := by exact_mod_cast b.hK
  have hh' : (0 : ℝ) < b.H := by linarith
  have hk' : (0 : ℝ) < b.K := by linarith
  have hn : (b.N : ℝ) = b.K ^ 3 * (b.H : ℝ)^2 := by
    unfold N L
    push_cast
    ring
  rw [hn, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num
  have h₁ := Real.log_le_sub_one_of_pos hk'
  have h₂ := Real.log_le_sub_one_of_pos hh'
  have h₃ : (b.K : ℝ) ≤ (b.K : ℝ)^3 := by
    simpa using (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b.K) (by decide : 1 ≤ 3))
  have h₄ : (b.H : ℝ) ≤ (b.H : ℝ)^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hh'.le, mul_le_mul_of_nonneg_left h₂ hh'.le,
    mul_le_mul h₄ h₃ hk'.le (sq_nonneg _),
    mul_le_mul_of_nonneg_left (le_trans (show (1 : ℝ) ≤ b.K by linarith) h₃) (sq_nonneg (b.H : ℝ)),
    hh']

private theorem tail_cost (z : ℤ) :
    Real.exp (-6 * depth b.H z) ≤ (b.N : ℝ)⁻¹ ^ (z.natAbs / b.N) := by
  let r := z.natAbs / b.N
  let d := depth b.H z
  have hh : (0 : ℝ) < b.H := by exact_mod_cast b.Hpos
  have hn : (0 : ℝ) < b.N := by exact_mod_cast b.Npos
  have hr : (b.N : ℝ) * r ≤ b.H * (d : ℝ) := by
    exact_mod_cast ((Nat.mul_div_le z.natAbs b.N).trans (depth_mul b.Hpos z))
  rw [← Real.exp_log (pow_pos (inv_pos.mpr hn) r), Real.log_pow, Real.log_inv]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_left _ hh
  change _ ≤ (b.H : ℝ) * (r * -Real.log b.N)
  unfold d at hr
  linarith only [mul_le_mul_of_nonneg_right b.scale_bound (Nat.cast_nonneg r), hr]

private theorem band_constant :
    1 / (9 * (b.K : ℝ)) ≤ (b.N : ℝ) * (1 / (2*b.L + 1 : ℝ)) * (1 / (2*b.L + 1 : ℝ)) := by
  have hk : (0 : ℝ) < b.K := by exact_mod_cast b.Kpos
  have hl : (1 : ℝ) ≤ b.L := by exact_mod_cast b.Lpos
  have hs : (b.L : ℝ)^2 = b.K * b.N := by exact_mod_cast b.Lsq
  field_simp
  nlinarith only [hl, hs, sq_nonneg ((b.L : ℝ) - 1)]

theorem lower (z : ℤ) : rate b.K ^ depth b.H z ≤ b.M.f z := by
  let d := depth b.H z
  let r := z.natAbs / b.N
  have hk : (1 : ℝ) ≤ b.K := by exact_mod_cast b.Kpos
  have hn : (0 : ℝ) < b.N := by exact_mod_cast b.Npos
  have hc : (1 / (18 * (b.K : ℝ))) ^ d ≤ 1 / (18 * b.K : ℝ) :=
    pow_le_of_le_one (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
      (depth_pos _ _).ne'
  have hr : rate b.K ^ d ≤ (b.N : ℝ)⁻¹ ^ r * (1 / (18 * (b.K : ℝ))) := by
    have he : rate b.K ^ d = Real.exp (-6 * d) * (1 / (18 * (b.K : ℝ))) ^ d := by
      rw [rate, div_pow, mul_comm (-6 : ℝ), Real.exp_nat_mul, div_pow, one_pow]
      ring
    rw [he]
    exact mul_le_mul (b.tail_cost z) hc (by positivity) (by positivity)
  have hf := F_band b.Lgt.le b.LltN (by rfl : 3 * b.N ≤ b.U)
    (Nat.mod_lt z.natAbs b.Npos).le (r := r)
  have ht : (z.natAbs % b.N + b.N * r) = z.natAbs := Nat.mod_add_div _ _
  rw [ht] at hf
  have he : F b.M.a b.M.t z = F (a (L := b.L) (U := b.U)) param (z.natAbs : ℤ) := by
    change F (a (L := b.L) (U := b.U)) param z = _
    rw [Int.natCast_natAbs]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, F_neg]
  have h0 : 0 < F b.M.a b.M.t 0 := lt_of_lt_of_le zero_lt_one
    (one_le_F_zero _ b.M.t_nonneg b.M.t_lt_one)
  have h2 : F b.M.a b.M.t 0 ≤ 2 := F0_upper b.Lgt b.LltU.le b.Ule
  change rate b.K ^ d ≤ F b.M.a b.M.t z / F b.M.a b.M.t 0
  rw [le_div_iff₀ h0, he]
  refine (mul_le_mul hr h2 h0.le (by positivity)).trans (le_trans ?_ hf)
  have h := mul_le_mul_of_nonneg_left b.band_constant (by positivity : 0 ≤ (b.N : ℝ)⁻¹ ^ r)
  convert h using 1 <;> ring

end Band

end Unity.HeightUpper.Harmonic
end
