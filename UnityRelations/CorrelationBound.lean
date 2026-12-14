module

public import UnityRelations.CorrelationInvariant
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniform mass bounds from the ranks of invariant submodules
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Module Submodule
open scoped Classical
variable {G κ : Type*} [AddCommGroup G] {w : G → ℝ}

/-- Logarithmic mass of a submodule. -/
def logMass (w : G → ℝ) (V : Submodule ℤ G) : ℝ :=
  Real.log (∑' x : V, w x)

theorem submass_pos (hw : ∀ x, 0 ≤ w x) (hs : Summable w) (h0 : w 0 = 1)
    (V : Submodule ℤ G) : 0 < ∑' x : V, w x := by
  refine (hs.subtype (fun x => x ∈ V)).tsum_pos (fun x => hw x) (0 : V) ?_
  simpa using (show 0 < w 0 by rw [h0]; exact zero_lt_one)

theorem logMass_mono (hw : ∀ x, 0 ≤ w x) (hs : Summable w) (h0 : w 0 = 1)
    {V W : Submodule ℤ G} (hVW : V ≤ W) : logMass w V ≤ logMass w W := by
  refine Real.log_le_log (submass_pos hw hs h0 V) ?_
  let e : V → W := fun x => ⟨x,hVW x.property⟩
  have he : Function.Injective e := fun x y h => Subtype.ext (congrArg (fun z : W => z.val) h)
  exact Summable.tsum_le_tsum_of_inj e he (fun x _ => hw x) (fun _ => le_rfl)
    (hs.subtype (fun x => x ∈ V)) (hs.subtype (fun x => x ∈ W))

theorem logMass_symmetry (e : G ≃ₗ[ℤ] G) (hs : ∀ x, w (e x) = w x)
    (V : Submodule ℤ G) : logMass w (V.map e.toLinearMap) = logMass w V := by
  unfold logMass
  rw [← (e.submoduleMap V).toEquiv.tsum_eq]
  exact congrArg Real.log (tsum_congr (fun x : V => hs x))

theorem logMass_bot (h0 : w 0 = 1) : logMass w (⊥ : Submodule ℤ G) = 0 := by
  unfold logMass
  rw [tsum_eq_single (0 : ↥(⊥ : Submodule ℤ G))]
  · simp [h0]
  · intro x hx
    exact (hx (Subsingleton.elim _ _)).elim

/-- Let M bound the total mass. If every nonzero invariant submodule
has rank at least d, then the mass on a submodule of rank h is at
most exp((log M / d) h). Only saturated pairs need supermodularity. -/
theorem submodule_mass_bound [Module.Finite ℤ G]
    (σ : κ → G ≃ₗ[ℤ] G) (hw : ∀ x, 0 ≤ w x) (hs : Summable w) (h0 : w 0 = 1)
    (sym : ∀ i x, w (σ i x) = w x)
    {d : ℕ} (hd : 0 < d)
    (rankInv : ∀ V : Submodule ℤ G, V ≠ ⊥ →
      (∀ i, V.map (σ i).toLinearMap = V) → d ≤ finrank ℤ V)
    {M : ℝ} (hM : ∑' x, w x ≤ M)
    (hsuper : ∀ V W, saturation V = V → saturation W = W →
      logMass w V + logMass w W ≤ logMass w (V ⊔ W) + logMass w (V ⊓ W))
    (V₀ : Submodule ℤ G) :
    (∑' x : V₀, w x) ≤ Real.exp (Real.log M / (d : ℝ) * finrank ℤ V₀) := by
  have hM1 : 1 ≤ M := by
    rw [← h0]
    exact (hs.le_tsum 0 (fun x _ => hw x)).trans hM
  have hp := Real.log_nonneg hM1
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let a := Real.log M / (d : ℝ)
  let D := fun V : Submodule ℤ G => logMass w V - a * finrank ℤ V
  have ha : 0 ≤ a := div_nonneg hp hd'.le
  have hcap (V : Submodule ℤ G) : logMass w V ≤ Real.log M :=
    Real.log_le_log (submass_pos hw hs h0 V)
      ((hs.tsum_subtype_le w (V : Set G) hw).trans hM)
  rw [← Real.log_le_iff_le_exp (submass_pos hw hs h0 V₀)]
  apply sub_nonpos.mp
  change D V₀ ≤ 0
  refine invariant_bound σ D ⟨Real.log M, fun V => ?_⟩ (fun V => ?_)
    (fun i V => ?_) (fun V W hv hw' => ?_) (fun V hV => ?_) V₀
  · exact (sub_le_self _ (mul_nonneg ha (Nat.cast_nonneg _))).trans (hcap V)
  · unfold D
    rw [finrank_saturation]
    exact sub_le_sub (logMass_mono hw hs h0 (le_saturation V)) le_rfl
  · unfold D
    rw [logMass_symmetry (σ i) (sym i), finrank_map_symmetry]
  · have hr := finrank_sup_inf V W
    have hr' : (finrank ℤ (V ⊔ W : Submodule ℤ G) : ℝ) + finrank ℤ (V ⊓ W : Submodule ℤ G) =
        (finrank ℤ V : ℝ) + finrank ℤ W := by exact_mod_cast hr
    unfold D
    linarith only [hsuper V W hv hw', congrArg (fun x : ℝ => a * x) hr']
  · by_cases hv : V = ⊥
    · subst V
      unfold D
      rw [logMass_bot h0]
      exact sub_nonpos.mpr (mul_nonneg ha (Nat.cast_nonneg _))
    · have hle : (d : ℝ) ≤ finrank ℤ V := by exact_mod_cast rankInv V hv hV
      apply sub_nonpos.mpr
      calc
        logMass w V ≤ Real.log M := hcap V
        _ = a * d := (div_mul_cancel₀ _ hd'.ne').symm
        _ ≤ a * finrank ℤ V := mul_le_mul_of_nonneg_left hle ha

end Unity.Correlation
end
