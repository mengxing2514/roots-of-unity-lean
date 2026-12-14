module

public import UnityRelations.EntropyGain
public import UnityRelations.Correlation

/-! Instantiate the symmetric-law argument with the actual normalized
Fourier coefficients, including summability and all translated moments. -/

@[expose] public section

noncomputable section

open Finset Real
open Unity.Correlation

namespace Unity.EntropyGain

theorem factor_eq_pow {α : Type*} {w : α → ℝ} (hw : ∀ x, 0 < w x) (r : ℕ) :
    factor (fun x => -Real.log (w x)) r = fun x => w x ^ r := by
  funext x
  rw [factor, neg_mul_neg, ← Real.log_pow, Real.exp_log (pow_pos (hw x) _)]

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

theorem fourier_shift (a : ι → G) (hp : ∀ i, 0 < t i) (ht : ∀ i, t i < 1)
    (gen : AddSubgroup.closure (Set.range a) = ⊤) :
    ShiftControl (fun x => -Real.log (f a t x)) := by
  have h0 : ∀ i, 0 ≤ t i := fun i => (hp i).le
  have hw := factor_eq_pow (f_pos a hp ht gen)
  constructor
  · intro r hr
    rw [hw]
    exact summable_pow_f a h0 ht hr
  · intro r hr V y
    rw [hw]
    exact shiftMass_le_mass a h0 ht V.toAddSubgroup hr y

variable [Module.Finite ℤ G] [DecidableEq G] {q : ℕ} {c : ℝ}

/-- Root-lattice form with the initial estimate on submodules. -/
theorem fourier_gain (a : ι → G) (hp : ∀ i, 0 < t i) (ht : ∀ i, t i < 1)
    (gen : AddSubgroup.closure (Set.range a) = ⊤) (hd : Doubles G) (gg : GGMT G)
    (hc : 0 ≤ c)
    (initial : ∀ V : Submodule ℤ G, (∑' x : V, f a t x) ≤ Real.exp (c * Module.finrank ℤ V))
    (hq : 65536 ≤ q) (small : 2 * (1 + 2 * incrementConstant) * c ≤ Real.log (2 * (q : ℝ))) :
    ForAllLaws (fun x => -Real.log (f a t x)) q := by
  refine gain_of_origin gg (energy a hp ht gen hd) (fourier_shift a hp ht gen) hc ?_ hq small
  intro V
  rw [factor_eq_pow (f_pos a hp ht gen)]
  simpa only [pow_one] using initial V

/-- The alternative input checks only symmetric finite subsets. -/
theorem fourier_gain_of_symmetric (a : ι → G) (hp : ∀ i, 0 < t i) (ht : ∀ i, t i < 1)
    (gen : AddSubgroup.closure (Set.range a) = ⊤) (hd : Doubles G) (gg : GGMT G)
    (hc : 0 ≤ c)
    (initial : ∀ S : Finset G, Symmetric S → (∑ x ∈ S, f a t x) ≤ Real.exp (c * dimension S))
    (hq : 65536 ≤ q) (small : 2 * (1 + 2 * incrementConstant) * c ≤ Real.log (2 * (q : ℝ))) :
    ForAllLaws (fun x => -Real.log (f a t x)) q := by
  refine gain_of_symmetric gg (energy a hp ht gen hd) (fourier_shift a hp ht gen) hc ?_ hq small
  intro S sym
  change (∑ x ∈ S, factor (fun x => -Real.log (f a t x)) 1 x) ≤ _
  rw [factor_eq_pow (f_pos a hp ht gen)]
  simpa only [pow_one] using initial S sym

/-- With a lower bound for the rank of the nonzero invariant submodules
only the GGMT theorem, field of generators and scalar budget remain. -/
theorem axisRank_gain (a : ι → G) (hp : ∀ i, 0 < t i) (hh : ∀ i, t i ≤ 1/2)
    (gen : AddSubgroup.closure (Set.range a) = ⊤) (hd : Doubles G) (gg : GGMT G)
    {d : ℕ} (hdim : 0 < d) (haxis : AxisRank a t d) (hq : 65536 ≤ q)
    (small : 8 * (1 + 2 * incrementConstant) * (∑ i, t i) ≤
      (d : ℝ) * Real.log (2 * (q : ℝ))) :
    ForAllLaws (fun x => -Real.log (f a t x)) q := by
  have ht : ∀ i, 0 ≤ t i := fun i => (hp i).le
  have hl : ∀ i, t i < 1 := fun i => lt_of_le_of_lt (hh i) (by norm_num)
  have hsum : 0 ≤ ∑ i, t i := sum_nonneg fun i _ => ht i
  have hd' : (0 : ℝ) < d := by exact_mod_cast hdim
  refine fourier_gain a hp hl gen hd gg (c := (4 * ∑ i, t i) / d) (by positivity)
    (axisRank_initial a ht hh hd hdim haxis) hq ?_
  rw [← mul_div_assoc, div_le_iff₀ hd']
  linarith only [small]

end Unity.EntropyGain
