module

public import LrrCompat.LatticeReduction
public import LrrCompat.ExtremalSubmodular
public import QL.Lattice.Euclid.Sub.Submodular
public import QL.Lattice.Euclid.Volume.Determinant

@[expose] public section

/-! Pass to a saturated near-minimizer at the largest rank in which the
infimum is approached. The variant only uses elementary submodularity
and does not use a reduction-basis or slope-filtration dependency. -/

namespace QL.CovolReduction

open Euclid Real
open scoped Pointwise

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Z L W : Submodule ℤ V}

/-- Integral Gram determinant obtained using the dual finite index. -/
theorem covol_ge_one (h : IsDiscreteLattice Z) (hZ : dual Z = Z) (hW : W ≤ Z) :
    1 ≤ covolume W := by
  have hW' := h.mono hW
  have e := hW'.isLat_dual.covol_eq_relIndex_mul (le_dual_of_integral hZ hW) hW'.rk_dual.symm
  have hf := hW'.isLat_dual.relIndex_ne_zero (le_dual_of_integral hZ hW) hW'.rk_dual.symm
  have he : covolume W ^ 2 = (W.toAddSubgroup.relIndex (dual W).toAddSubgroup : ℝ) := by
    rw [sq]
    calc
      _ = _ := congrArg (· * covolume W) e
      _ = _ := by rw [mul_assoc, hW'.covol_dual, mul_one]
  have hn : (1 : ℝ) ≤ (W.toAddSubgroup.relIndex (dual W).toAddSubgroup : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hf
  have hw := hW'.covol_pos
  rw [← he] at hn
  nlinarith

theorem invariant_bad (h : IsDiscreteLattice L) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (floor : ∀ W ≤ L, b ^ latticeRank W ≤ covolume W)
    (bad : ∃ W ≤ L, covolume W < a ^ latticeRank W) :
    ∃ T : Sat L, covolume T.1 < a ^ latticeRank T.1 ∧
      ∀ f : V →ₗ[ℝ] V, linearImage f L = L →
        (∀ x ∈ linearSpan L, ‖f x‖ = ‖x‖) → linearImage f T.1 = T.1 := by
  let r (T : Sat L) := latticeRank T.1
  let c (T : Sat L) := log (covolume T.1) - log a * r T
  have hsBound : BddBelow (Set.range c) := by
    use -((latticeRank L : ℝ) * |log b - log a|)
    rintro _ ⟨T,rfl⟩
    have hfloor := Real.log_le_log (by positivity : 0 < b ^ r T) (floor _ T.2.le)
    have hr : (r T : ℝ) ≤ latticeRank L := by exact_mod_cast h.rk_mono T.2.le
    rw [Real.log_pow] at hfloor
    have k := mul_le_mul_of_nonneg_left (neg_abs_le (log b - log a)) (show 0 ≤ (r T : ℝ) by positivity)
    change _ ≤ log (covolume T.1) - log a * r T
    nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (log b - log a))]
  have hsRank (T : Sat L) : r T ≤ latticeRank L := h.rk_mono T.2.le
  have hstrict {T U : Sat L} (hlt : T < U) : r T < r U :=
    (T.2.of_le hlt.le U.2.le).rk_lt (U.isLat h) (fun he => hlt.ne (Subtype.ext he))
  have hsub (T U : Sat L) : c (T ⊓ U) + c (T ⊔ U) ≤ c T + c U := by
    have e := h.log_covol_inf_add_sup_le T.2.le U.2 (log a)
    have hd := h.rk_satOf (sup_le T.2.le U.2.le)
    have hh := Real.log_le_log ((T ⊔ U).isLat h).covol_pos (h.covol_satOf_le (sup_le T.2.le U.2.le))
    rw [Sat.sup_eq] at hh
    simp only [Sat.sup_eq, Sat.coe_inf, c,r,hd]
    linarith
  have hneg : ∃ T, c T < 0 := by
    obtain ⟨W,hW,hlt⟩ := bad
    let T := satOf L W
    have e := (h.covol_satOf_le hW).trans_lt hlt
    rw [← h.rk_satOf hW] at e
    have he := Real.log_lt_log (T.isLat h).covol_pos e
    rw [Real.log_pow] at he
    exact ⟨T, sub_neg.mpr (he.trans_le (by rw [mul_comm]))⟩
  obtain ⟨T,ht,hmax⟩ := Unity.ExtremalSubmodular.exists_locally_maximal_near_inf c r hsRank hstrict hsub hsBound hneg
  have hT := T.isLat h
  refine ⟨T, ?_, ?_⟩
  · have hp : a ^ r T ∈ Set.Ioi (0 : ℝ) := pow_pos ha _
    apply (Real.strictMonoOn_log.lt_iff_lt (show covolume T.1 ∈ Set.Ioi (0 : ℝ) from hT.covol_pos) hp).mp
    rw [Real.log_pow]
    exact (sub_neg.mp ht).trans_le (by rw [mul_comm])
  · intro f hf hnorm
    let W' := linearImage f T.1
    have hw : W' ≤ L := hf ▸ (Submodule.map_mono T.2.le :
      linearImage f T.1 ≤ linearImage f L)
    have he := hT.isometric_linearImage (fun x hx => hnorm x (Submodule.span_mono T.2.le hx))
    let U := satOf L W'
    have hr : r U = r T := (h.rk_satOf hw).trans he.rk_eq
    have hc : c U ≤ c T := by
      change log (covolume U.1) - log a * r U ≤ log (covolume T.1) - log a * r T
      rw [hr, ← he.covol_eq]
      exact sub_le_sub_right (Real.log_le_log (U.isLat h).covol_pos (h.covol_satOf_le hw)) _
    have hWT : W' ≤ T.1 := (le_satOf hw).trans (hmax U hr hc)
    exact hT.eq_of_covol_le hWT he.rk_eq (by rw [he.covol_eq])

end QL.CovolReduction
