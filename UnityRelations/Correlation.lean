module

public import UnityRelations.CorrelationEnergy
public import UnityRelations.CorrelationInitial
public import UnityRelations.CorrelationSymmetry

/-!
# Submodule mass for a signed geometric law

For a weighted family of generators, AxisRank bounds the ranks of
nonzero invariant submodules from below. The mass estimate below
combines that input with the discrete correlation inequality. Repeating
the label weights t_j at m positions replaces their total by m ∑ t_j.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Module
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Module.Finite ℤ G] {t : ι → ℝ}

/-- Initial bound for the parameter b(1) in the entropy argument. -/
theorem axisRank_initial (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hh : ∀ i, t i ≤ 1/2)
    (hd : Doubles G) {d : ℕ} (hdim : 0 < d) (haxis : AxisRank a t d)
    (V : Submodule ℤ G) :
    (∑' x : V, f a t x) ≤ Real.exp ((4 * ∑ i, t i) / d * finrank ℤ V) := by
  have hlt : ∀ i, t i < 1 := fun i => lt_of_le_of_lt (hh i) (by norm_num)
  have htotal : (∑' x, f a t x ^ 1) ≤ Real.exp (4 * ∑ i, t i) := by
    simpa only [pow_one] using tsum_f_le_exp a ht hh
  simpa only [pow_one,Real.log_exp] using
    axisRank_mass_bound a ht hlt hd hdim haxis (r := 1) zero_lt_one htotal V

end Unity.Correlation
end
