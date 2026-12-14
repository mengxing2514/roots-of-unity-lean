module

public import UnityRelations.CorrelationMoments
public import UnityRelations.EntropyGainDefs

/-!
# The energy of a signed geometric law
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

/-- The logarithmic version of the correlation inequality, in the form
used in the entropy increment. -/
theorem energy (a : ι → G) (hpos : ∀ i, 0 < t i) (hlt : ∀ i, t i < 1)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) (hd : Doubles G) :
    Unity.EntropyGain.Energy (fun x => -Real.log (f a t x)) := by
  have ht : ∀ i, 0 ≤ t i := fun i => (hpos i).le
  have hp := f_pos a hpos hlt hgen
  constructor
  · intro x
    exact neg_nonneg.mpr (Real.log_nonpos (hp x).le (f_le_one a ht hlt x))
  · intro x
    rw [f_neg]
  · intro x y
    have h := Real.log_le_log (mul_pos (pow_pos (hp x) 2) (pow_pos (hp y) 2))
      (correlation a ht hlt hd x y)
    rw [Real.log_mul (pow_pos (hp x) 2).ne' (pow_pos (hp y) 2).ne',
      Real.log_mul (hp (x+y)).ne' (hp (x-y)).ne', Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith

end Unity.Correlation
end
