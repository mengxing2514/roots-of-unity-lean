module

public import UnityRelations.HeightUpperGain
public import UnityRelations.HeightUpperTail

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Rough

open Unity.Correlation Finset
open scoped Classical

open Unity.MomentInsertion Unity.MergedAxes Unity.MomentInduction Unity.EntropyGain
open Unity.PrimeProducts

open Harmonic

/-- Simultaneous bounds for every sufficiently rough support. -/
structure Choice where
  D : ℝ
  A : ℝ
  K : ℕ
  hD : 1 ≤ D
  hA : 1000*(D+1) ≤ A
  haxes : AxisEstimates theta D
  bounds : ListBounds theta D A
  hK : 6 ≤ K
  low : cutoff theta 65536 < K
  small : 6 / (K : ℝ) ≤ Real.exp (-4*A)
  s : ℕ
  hs : 1 ≤ s
  padding : 4 * Model.gainFactor * D ≤ s
  d : ℕ
  hd : 1 ≤ d
  β : ℝ
  hβ : 1 < β
  hsβ : (fraction theta) ^ (-β) ≤ 2
  start : ∀ z : ℕ, ∀ hz : cutoff theta 65536 < z, ∀ B : List ℕ, B.Nodup →
    (∀ p ∈ B, p.Prime ∧ (2*z) ^ d ≤ p) → (Guard.mk z β hz hβ hsβ).Holds B

theorem exists_choice : Nonempty Choice := by
  obtain ⟨D, A, hD, hA, haxes⟩ := estimates (half_lt_fraction theta_pos)
    (fraction_lt_one theta_le_one)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (6 / Real.exp (-4*A))
    ((cutoff theta 65536 + 6 : ℕ) : ℝ))
  have hc : cutoff theta 65536 + 6 < K :=
    Nat.cast_lt.mp ((le_max_right _ _).trans_lt hK)
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hsmall : 6 / (K : ℝ) ≤ Real.exp (-4*A) := by
    rw [div_le_iff₀ hk, mul_comm]
    exact (div_lt_iff₀ (Real.exp_pos _)).mp ((le_max_left _ _).trans_lt hK) |>.le
  obtain ⟨s, hs⟩ := exists_nat_gt (4 * Model.gainFactor * D)
  have hspos : 1 ≤ s := by
    have := Model.gainFactor_pos
    exact Nat.cast_pos.mp ((show (0 : ℝ) < 4 * Model.gainFactor * D by positivity).trans hs)
  obtain ⟨β, d, hβ, hsβ, hd, hstart⟩ := exists_guard_power
  refine ⟨⟨D, A, K, hD, ?_, ?_, ?_, by omega, by omega, hsmall, s, hspos, hs.le, d, hd,
    β, hβ, hsβ, hstart⟩⟩
  · exact hA
  · intro B hB q hq
    exact ⟨(haxes B hB q hq).1, (haxes B hB q hq).2.1⟩
  · intro B hB q hq
    exact ⟨(haxes B hB q hq).1, (haxes B hB q hq).2.2⟩

namespace Choice

variable (c : Choice) {H : ℕ}

def band (hH : 1 ≤ H) : Band := ⟨H, c.K, hH, c.hK⟩

def z (H : ℕ) := (3*c.K*H)^c.s

theorem base_le (hH : 1 ≤ H) : c.K ≤ 3*c.K*H :=
  (by have := Nat.mul_le_mul_left (3*c.K) hH; omega)

theorem z_ge (_hH : 1 ≤ H) : 3*c.K*H ≤ c.z H :=
  Nat.le_self_pow (by have := c.hs; omega) _

theorem z_large (hH : 1 ≤ H) : cutoff theta 65536 < c.z H :=
  c.low.trans_le ((c.base_le hH).trans (c.z_ge hH))

def guard (hH : 1 ≤ H) : Guard := ⟨c.z H, c.β, c.z_large hH, c.hβ, c.hsβ⟩

theorem holds (hH : 1 ≤ H) {B : List ℕ} (hd : B.Nodup)
    (hp : ∀ p ∈ B, p.Prime ∧ (6*c.K*H)^(c.s*c.d) ≤ p) : (c.guard hH).Holds B := by
  refine c.start (c.z H) (c.z_large hH) B hd (fun p h => ⟨(hp p h).1, ?_⟩)
  have h2 : 2 ≤ 2 ^ c.s := Nat.le_self_pow (Nat.ne_of_gt c.hs) _
  refine le_trans ?_ (hp p h).2
  rw [pow_mul, show 6*c.K*H = 2*(3*c.K*H) by ring, mul_pow 2 (3*c.K*H) c.s]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h2) _

theorem regime (hH : 1 ≤ H)
    (dim : ∀ (G : Type) [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G], GGMT G) :
    Regime (c.guard hH) (c.band hH).M c.D c.A := by
  have gg (B : List ℕ) : GGMT ((c.band hH).M.run B).G := by
    let : Module.Free ℤ (c.band hH).M.G := (inferInstance : Module.Free ℤ ℤ)
    let : Module.Finite ℤ (c.band hH).M.G := (inferInstance : Module.Finite ℤ ℤ)
    let := (c.band hH).M.run_free B
    let := (c.band hH).M.run_finite B
    exact dim _
  refine harmonic_regime _ c.hD c.hA c.haxes c.bounds gg c.small (c.z_ge hH) ?_
  change Model.gainFactor * Real.log (3 * c.K * H : ℝ) * c.D ≤ Real.log (↑(c.z H) : ℝ) / 4
  rw [z, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow]
  have hl : 1 ≤ (3 * c.K * H : ℝ) := by
    exact_mod_cast ((show 1 ≤ c.K by have := c.hK; omega).trans (c.base_le hH))
  linarith only [mul_le_mul_of_nonneg_right c.padding (Real.log_nonneg hl)]

end Choice

end Unity.HeightUpper.Rough
end
