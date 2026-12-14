module

public import UnityRelations.EntropyGainIncrement
public import UnityRelations.EntropyGainMass

/-! The partition sum at twice the inverse temperature. The only analytic
hypothesis on the energy besides its affine profile is two-copy correlation. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise

namespace Unity.EntropyGain

variable {G : Type*} [AddCommGroup G] {ℓ : G → ℝ} {b : ℕ → ℝ} {r : ℕ}

/-- Finite sections already suffice. The Gibbs law on S has energy
coefficient 2r and its difference is compared at coefficient r. -/
theorem doubled_partition (gg : GGMT G) (hs : Energy ℓ)
    {a : ℝ} (mass : AffineMass ℓ r a) (ha : 0 ≤ a) (S : Finset G) (sym : Symmetric S) (hS : S.Nonempty) :
    (1 + incrementConstant * (1 + a)) * Real.log (partition S ℓ (2*r)) ≤
      incrementConstant * (1+a) * a * dimension S := by
  classical
  let p := gibbsWeight S ℓ (2*r)
  let c := incrementConstant * (1+a)
  have hc : 0 ≤ c := mul_nonneg (by linarith [incrementConstant_ge]) (by positivity)
  have hp : Law S p := gibbs_law hS ℓ _
  have he : entropy S p = Real.log (partition S ℓ (2*r)) + 2 * (r : ℝ) * mean S p ℓ := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using gibbs_entropy hS ℓ (2*r)
  have hi : entropy S p ≤ c * (diffEntropy S p - entropy S p) + r * mean S p ℓ :=
    increment gg mass ha hp
  have even : ∀ x, p (-x) = p x := by
    intro x
    simp [p, gibbsWeight, hs.even]
  have hd := hp.diff_entropy_le sym even hs mass
  have hm : 0 ≤ (r : ℝ) * mean S p ℓ := mul_nonneg (Nat.cast_nonneg r)
    (hp.mean_nonneg fun x _ => hs.nonneg x)
  rw [he] at hi
  change (1+c) * Real.log (partition S ℓ (2*r)) ≤ c * a * dimension S
  linarith only [hi, mul_le_mul_of_nonneg_left hd hc, hm]

/-- Passing from finite sections to the least admissible exponent. -/
theorem rate_doubling (gg : GGMT G) (hs : Energy ℓ)
    (profile : Profile ℓ b) (hr : 1 ≤ r) :
    b (2*r) ≤ incrementConstant * (1 + b r) * (b r - b (2*r)) := by
  let c := incrementConstant * (1+b r)
  have hb := profile.nonneg r hr
  have hc : 0 ≤ c := mul_nonneg (by linarith [incrementConstant_ge]) (by positivity)
  have hc' : 0 < 1 + c := by positivity
  have hup : b (2*r) ≤ c * b r / (1+c) := by
    apply profile.least (2*r) (by omega) _ (by positivity)
    intro S sym
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa [partition] using (Real.exp_pos (c * b r / (1+c) * dimension (∅ : Finset G))).le
    rw [← Real.log_le_iff_le_exp (partition_pos hS ℓ _), div_mul_eq_mul_div, le_div_iff₀ hc',
      mul_comm _ (1+c)]
    exact doubled_partition gg hs (profile.affine r hr) hb S sym hS
  have hh := (le_div_iff₀ hc').mp hup
  change b (2*r) ≤ c * (b r - b (2*r))
  linarith only [hh]

/-- At every rate at least one, the decrease has a fixed positive size. -/
theorem rate_drop (gg : GGMT G) (hs : Energy ℓ)
    (profile : Profile ℓ b) (hr : 1 ≤ r) (hb : 1 ≤ b r) :
    1 / (1 + 2*incrementConstant) ≤ b r - b (2*r) := by
  have hc : 0 < incrementConstant := by linarith [incrementConstant_ge]
  have hu := rate_doubling gg hs profile hr
  have hx : 0 < 1 + incrementConstant * (1 + b r) := by
    have hpos : 0 < b r := by linarith
    positivity
  apply le_of_mul_le_mul_left _ hx
  calc
    _ ≤ b r := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + 2*incrementConstant)]
      linarith only [hb, mul_nonneg hc.le (sub_nonneg.mpr hb)]
    _ ≤ _ := by linarith only [hu]

end Unity.EntropyGain
