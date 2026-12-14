module

public import UnityRelations.MomentInductionGrid
public import UnityRelations.MomentInductionCore
public import UnityRelations.AxisModel
public import UnityRelations.HeavyRowsCover

@[expose] public section

/-! The normalized recurrence and the two estimates for rows supply
the frequent and sparse classes in the moment induction. -/

noncomputable section
namespace Unity.MomentInduction

open Unity.HeavyRows Unity.EntropyGain Unity.RectangleEntropy Unity.MergedAxes
open scoped Classical

/-- Only the entropy gain for the current model is needed to split
its power sum. The same t and theta are used in all three old moments. -/
theorem model_split (M : Correlation.Model)
    (hgen : AddSubgroup.closure (Set.range M.a) = ⊤) (B : List ℕ) (q p : ℕ)
    (h : Allowed (fraction theta) (p :: q :: B)) (hp : q ≤ p)
    (hg : ForAllLaws (fun x => -Real.log ((M.run B).f x)) q) :
    ∃ H S Z, Split M.moments M.peakValue theta B q p H S Z := by
  have haxes := h.axes (half_lt_fraction theta_pos)
  have hq : 2 ≤ q := haxes q (by simp)
  have hB : 0 ∉ B := fun h0 => by have := haxes 0 (by simp [h0]); omega
  have hp' : 0 < p := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have nf := (M.run B).normal
  have hf := (M.run B).f_pos (M.run_generates hgen B)
  refine ⟨heavy (M.run B).f (d+1) p,sparse (M.run B).f d p,grid (M.run B).f d,?_⟩
  refine ⟨?_,fun l _ _ => heavy_nonneg nf _ _ l,?_,sparse_nonneg nf _ _,
    grid_nonneg nf _,sparse_norm nf hp,?_⟩
  · have hqB : 0 ∉ (d+1) :: B := by simp [hB]
    rw [M.moments_E hqB hp']
    have hfun : (M.run ((d+1) :: B)).f =
        (fun y : Fin d → (M.run B).G => R (M.run B).f y /
          (1 + moment (M.run B).f (d+1))) := funext (M.run_cons_f B d)
    rw [hfun]
    exact cover_normalized nf hp'
  · intro l hl hlq
    rw [M.moments_E hB hp',M.moments_E hB (by omega : 0 < d+1-l)]
    exact minkowski nf hp' (by omega)
  · intro hz
    rw [M.moments_E hB (reference_order_pos hq)]
    exact grid_entropy hq nf hf hg (fun _ hx => M.le_peakValue hx) hz

end Unity.MomentInduction
end
