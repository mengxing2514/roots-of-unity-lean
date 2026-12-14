module

public import UnityRelations.ColourMertens
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! The analytic endpoint for the sharp packing bound on primorials. -/

namespace Unity.ColourLowerLimit

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

def G (n : ℕ) : ℝ := Boundary.euler (Boundary.primesTo n)
def W (n : ℕ) : ℝ := ∑ p ∈ Boundary.primesTo n, log (p : ℝ) / ((p : ℝ) - 1)

variable {f : ℕ → ℝ} {a C : ℝ}

private theorem Tlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem normlog_limit
    (h : ∀ n : ℕ, 2 ≤ n → |f n - a * log (n : ℝ)| ≤ C) :
    Tendsto (fun n : ℕ => f n / log (n : ℝ)) atTop (𝓝 a) := by
  have hC : Tendsto (fun n : ℕ => C / log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Tlog
  have hZ : Tendsto (fun n : ℕ => f n / log (n : ℝ) - a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hC
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp := log_pos hn'
    rw [Real.norm_eq_abs, ← mul_div_cancel_right₀ a hp.ne', ← sub_div,
      abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
    exact h n hn
  simpa only [sub_add_cancel, zero_add] using hZ.add_const a

theorem G_limit : Tendsto (fun n : ℕ => G n / log (n : ℝ)) atTop
    (𝓝 (exp eulerMascheroniConstant)) := by
  obtain ⟨C, _, h⟩ := ColourMertens.euler_prefix_bound
  exact normlog_limit h

theorem W_limit : Tendsto (fun n : ℕ => W n / log (n : ℝ)) atTop (𝓝 1) := by
  obtain ⟨C, _, h⟩ := ColourMertens.log_prime_weight_bound
  apply normlog_limit (C := C)
  simpa only [W, one_mul] using h

theorem G_pos (n : ℕ) : 0 < G n := by
  unfold G Boundary.euler
  apply prod_pos
  intro p hp
  have h := Boundary.factor_pos (Boundary.mem_primesTo.mp hp).2
  have hp' : (0 : ℝ) < p := by linarith
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))

private theorem G_atTop : Tendsto G atTop atTop := by
  have h := (Tlog.atTop_mul_pos (exp_pos _) G_limit)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hp : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  field_simp

theorem log_constG_limit {B : ℝ} (hB : 0 < B) :
    Tendsto (fun n : ℕ => log (B * G n) / log (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall : Tendsto (fun n : ℕ => log (B * G n) / (B * G n)) atTop (𝓝 0) :=
    hlog.comp (G_atTop.const_mul_atTop hB)
  have hh := hsmall.mul (G_limit.const_mul B)
  apply (show Tendsto (fun n : ℕ => log (B * G n) / (B * G n) *
      (B * (G n / log (n : ℝ)))) atTop (𝓝 0) by simpa using hh).congr'
  filter_upwards with n
  have hg := G_pos n
  field_simp [hB.ne', hg.ne']

/-- Exact leading constant from the logarithmic packing inequality.
The constant B is allowed to depend on the fixed coefficient height. -/
theorem sharp_constant {H : ℕ} {q B : ℝ} (hB : 0 < B)
    (hpack : ∀ n : ℕ, 3 ≤ n →
      2 * G n * log ((H : ℝ) + 1) ≤ q * (W n + log (B * G n))) :
    2 * exp eulerMascheroniConstant * log ((H : ℝ) + 1) ≤ q := by
  have hl := (G_limit.const_mul 2).mul_const (log ((H : ℝ) + 1))
  have hr := (W_limit.add (log_constG_limit hB)).const_mul q
  have hev : ∀ᶠ n : ℕ in atTop, 2 * (G n / log (n : ℝ)) * log ((H : ℝ) + 1) ≤
      q * (W n / log (n : ℝ) + log (B * G n) / log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hp : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    have he := div_le_div_of_nonneg_right (hpack n hn) hp.le
    convert he using 1 <;> ring
  simpa only [add_zero, mul_one] using le_of_tendsto_of_tendsto hl hr hev

end
end Unity.ColourLowerLimit
