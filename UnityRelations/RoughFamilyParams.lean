module

public import UnityRelations.MergedAxesMertens
public import UnityRelations.RoughTreeBase

/-!
# Parameters for counting connected sets

At depth the ceiling of twice the logarithm, the binary splits cover
every subset of the available primes. A fourth power cutoff keeps the
accumulated size inflation below two.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughFamily
open Finset Real Filter Unity.RoughTree

/-- Sufficient bounds to use the estimate for a fixed prime support. -/
structure Budget (N D : ℕ) (y : ℝ) : Prop where
  positive : 1 ≤ N
  cutoff : 2 < y
  nonneg : 0 ≤ loss N y
  small : loss N y < 1
  lower : 1 ≤ loss N y * y
  depth : N + 1 ≤ 2 ^ D
  bound : ∀ l : ℕ, l ≤ N → (2 * (N : ℝ) + 1) ^ cost (loss N y) D l ≤ exp (28 * N)

private theorem log4_lower : 1 ≤ log 4 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith only [Unity.MergedAxes.half_le_log_two]

private theorem log8_upper : log 8 ≤ 3 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem bounds {L : ℝ} (hL : 16 ≤ L) :
    2 < L ^ 4 ∧ 1 ≤ log (L ^ 4 - 1) ∧ log (L ^ 4 - 1) ≤ L ∧
      3 * L ^ 3 ≤ L ^ 4 - 1 := by
  have h₀ : 0 < L := by linarith
  have h₁ : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith : 1 ≤ L)
  have h₂ := mul_le_mul_of_nonneg_right hL (pow_nonneg h₀.le 3)
  have h₃ : 4 ≤ L ^ 4 - 1 := by nlinarith only [h₁, h₂]
  refine ⟨by linarith, log4_lower.trans (Real.log_le_log (by norm_num) h₃), ?_, ?_⟩
  · have hlog := Real.log_le_sub_one_of_pos (show 0 < L / 8 by positivity)
    rw [Real.log_div h₀.ne' (by norm_num)] at hlog
    refine (Real.log_le_log (by linarith : 0 < L ^ 4 - 1) (sub_le_self _ zero_le_one)).trans ?_
    rw [Real.log_pow]
    norm_num
    linarith only [hL, hlog, log8_upper]
  · nlinarith only [h₁, h₂]

private theorem depth_bounds {N : ℕ} (hN : 1 ≤ N) {L : ℝ} (hl : L = log (4 * N))
    (hL : 16 ≤ L) :
    N + 1 ≤ 2 ^ ⌈2 * L⌉₊ ∧ (⌈2 * L⌉₊ : ℝ) + 1 ≤ 3 * L := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · have h : log ((N : ℝ) + 1) ≤ log (2 ^ ⌈2 * L⌉₊) := by
      rw [Real.log_pow]
      have h1 : log ((N : ℝ) + 1) ≤ L := by
        rw [hl]
        exact Real.log_le_log (by positivity) (by linarith)
      linarith only [h1, Nat.le_ceil (2 * L),
        mul_le_mul_of_nonneg_left Unity.MergedAxes.half_le_log_two
          (Nat.cast_nonneg (α := ℝ) ⌈2 * L⌉₊)]
    have := (Real.log_le_log_iff (by positivity) (by positivity)).mp h
    exact_mod_cast this
  · linarith only [hL, Nat.ceil_lt_add_one (show 0 ≤ 2 * L by linarith)]

private theorem loss_bounds {L : ℝ} (hL : 16 ≤ L) {D : ℕ}
    (hD : (D : ℝ) + 1 ≤ 3 * L) :
    let δ := L / ((L ^ 4 - 1) * log (L ^ 4 - 1))
    0 ≤ δ ∧ δ < 1 ∧ 1 ≤ δ * L ^ 4 ∧
      ((D : ℝ) + 1) * δ * L ≤ 1 ∧ 1 / 2 ≤ (1 - δ) ^ D := by
  obtain ⟨hy, hlog, htop, hden⟩ := bounds hL
  let q := (L ^ 4 - 1) * log (L ^ 4 - 1)
  let δ := L / q
  have hl : 0 < L := by linarith
  have hp : 0 < L ^ 4 - 1 := by linarith
  have hq : 0 < q := mul_pos hp (by linarith)
  have hd : 0 < δ := div_pos hl hq
  have hlo : 1 ≤ δ * L ^ 4 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hq, one_mul, mul_comm L]
    exact mul_le_mul (sub_le_self _ zero_le_one) htop (by linarith) (by positivity)
  have hprod : ((D : ℝ) + 1) * δ * L ≤ 1 := by
    calc
      _ ≤ 3 * L * δ * L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD hd.le) hl.le
      _ = 3 * L ^ 3 / q := by dsimp only [δ]; ring
      _ ≤ 1 := (div_le_one hq).mpr (hden.trans (le_mul_of_one_le_right hp.le hlog))
  have hmul : ((D : ℝ) + 1) * δ ≤ 1 / 2 := by
    linarith only [hprod, mul_le_mul_of_nonneg_left hL
      (show 0 ≤ ((D : ℝ) + 1) * δ by positivity)]
  have hd' : δ < 1 := by
    linarith only [hmul, mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hd.le]
  refine ⟨hd.le, hd', hlo, hprod, ?_⟩
  have hpow := one_add_mul_le_pow (show -2 ≤ -δ by linarith) D
  rw [sub_eq_add_neg]
  exact le_trans (by linarith only [hmul, hd] : 1 / 2 ≤ 1 + (D : ℝ) * -δ) hpow

theorem parameters {N : ℕ} (hN : 1 ≤ N) (hL : 16 ≤ log (4 * (N : ℝ))) :
    Budget N ⌈2 * log (4 * (N : ℝ))⌉₊ (log (4 * (N : ℝ)) ^ 4) := by
  let L := log (4 * (N : ℝ))
  let D := ⌈2 * L⌉₊
  let δ := loss N (L ^ 4)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hdepth, hD⟩ := depth_bounds hN rfl hL
  obtain ⟨h0, h1, hlow, hprod, hinfl⟩ := loss_bounds hL hD
  refine ⟨hN, (bounds hL).1, h0, h1, hlow, hdepth, ?_⟩
  intro l hl
  have hδ : 0 ≤ δ := h0
  have hlog : log (2 * N + 1) ≤ L := Real.log_le_log (by positivity) (by linarith)
  have hmul : ((D : ℝ) + 1) * δ * log (2 * N + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans hprod
  have hhalf : 1 / 2 ≤ (1 - δ) ^ D := hinfl
  change (2 * (N : ℝ) + 1) ^ cost δ D l ≤ exp (28 * N)
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, cost, ← mul_div_assoc,
    div_le_iff₀ (by linarith only [hhalf] : 0 < (1 - δ) ^ D)]
  calc
    _ = 14 * (((D : ℝ) + 1) * δ * log (2 * N + 1)) * l := by ring
    _ ≤ 14 * 1 * (N : ℝ) := mul_le_mul (mul_le_mul_of_nonneg_left hmul (by norm_num))
      (by exact_mod_cast hl) (by positivity) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) N)]

theorem eventual_budget :
    ∀ᶠ N : ℕ in atTop, Budget N ⌈2 * log (4 * (N : ℝ))⌉₊ (log (4 * (N : ℝ)) ^ 4) := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 16)] with N hN h
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  exact parameters hN (le_trans h (Real.log_le_log hn (by linarith)))

end Unity.RoughFamily
end
