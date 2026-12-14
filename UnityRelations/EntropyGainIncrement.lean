module

public import UnityRelations.EntropyGainPacket

/-! The entropy increment from the GGMT dimension theorem and affine mass.
The finite-sample statement keeps the error term explicit. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise

namespace Unity.EntropyGain

theorem incrementConstant_ge : 1 ≤ incrementConstant := by
  have h : 0 < (40 : ℝ) / Real.log 2 := by positivity
  unfold incrementConstant
  linarith

theorem gainConstant_pos : 0 < gainConstant :=
  div_pos zero_lt_one (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one incrementConstant_ge))

theorem gainConstant_le_one : gainConstant ≤ 1 := by
  have hc := incrementConstant_ge
  rw [gainConstant, div_le_one (by linarith : (0 : ℝ) < 2 * incrementConstant)]
  linarith

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {p ℓ : G → ℝ} {r : ℕ} {b : ℝ}

theorem increment_tolerance (gg : GGMT G) (mass : AffineMass ℓ r b) (hb : 0 ≤ b)
    (h : Law S p) {δ : ℝ} (hd : 0 < δ) :
    entropy S p ≤ 2*δ + (17 + 40 / Real.log 2 * b) * (2*doubling S p + 6*δ) +
      r * (mean S p ℓ + δ) := by
  obtain ⟨n, hn, A, cost, size, diff⟩ := h.packet ℓ hd
  obtain ⟨B, hBA, hsize, hdim⟩ := gg.extract A size diff
  have hcost (x : Fin n → G) (hx : x ∈ B) :
      Real.exp (-(r : ℝ) * (n * (mean S p ℓ + δ))) ≤
      Real.exp (-(r : ℝ) * ∑ i, ℓ (x i)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (cost x (hBA hx))
      (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hB : (B.card : ℝ) * Real.exp (-(r : ℝ) * (n * (mean S p ℓ + δ))) ≤
      Real.exp (b * dimension B) := by
    simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum hcost).trans (mass n B)
  have hlog := (mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le).trans hB
  rw [← Real.exp_add, Real.exp_le_exp] at hlog
  have hh := hlog.trans (mul_le_mul_of_nonneg_left hdim hb)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by exact_mod_cast hn)
  linarith only [hh]

/-- Let the tolerance decrease to zero, without any choice of a sequence of
typical sets compatible between sample sizes. -/
theorem increment_tight (gg : GGMT G) (mass : AffineMass ℓ r b) (hb : 0 ≤ b)
    (h : Law S p) :
    entropy S p ≤ 2 * (17 + 40 / Real.log 2 * b) * doubling S p +
      r * mean S p ℓ := by
  by_contra! hlt
  let e := 2 + 6 * (17 + 40 / Real.log 2 * b) + r
  let gap := entropy S p - (2 * (17 + 40 / Real.log 2 * b) * doubling S p + r * mean S p ℓ)
  have he : 0 < 2*e := by unfold e; positivity
  have hg : 0 < gap := sub_pos.mpr hlt
  let δ := gap / (2*e)
  have hd : 0 < δ := div_pos hg he
  have heq : 2*e * δ = gap := mul_div_cancel₀ _ he.ne'
  have hh := increment_tolerance gg mass hb h hd
  unfold e gap at heq
  linarith only [hh, heq, hlt]

/-- Section 4, (increment). The value of C₀ is independent of the lattice,
the weight and the law. In particular this applies to laws on a single fibre. -/
theorem increment (gg : GGMT G) (mass : AffineMass ℓ r b) (hb : 0 ≤ b)
    (h : Law S p) :
    entropy S p ≤ incrementConstant * (1 + b) * doubling S p + r * mean S p ℓ := by
  have hi := increment_tight gg mass hb h
  have hB : 0 ≤ (40 : ℝ) / Real.log 2 + 17 * b := by positivity
  unfold incrementConstant
  linarith only [hi, mul_nonneg hB h.doubling_nonneg]

end Unity.EntropyGain
