module

public import UnityRelations.AxisEstimatesBasic
public import UnityRelations.AxisRank
public import UnityRelations.EntropyGainCorrelation

/-!
# Passing the list estimate to the entropy gain

All lengths, including repeated lengths introduced by merging, contribute
both to the mass and to the lower bound on the invariant rank.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model
open Unity.MomentInsertion Unity.MomentInduction Unity.MergedAxes Unity.EntropyGain
open scoped Classical
variable (M : Model)

/-- The cost multiplier in the hypothesis of the entropy gain. -/
def gainFactor : ℝ := 8 * (1 + 2 * incrementConstant)

theorem gainFactor_pos : 0 < gainFactor := by
  unfold gainFactor
  linarith only [incrementConstant_ge]

theorem rank_product_pos {B : List ℕ} (hb : ∀ p ∈ B, 2 ≤ p) :
    0 < (B.map (fun p => p-1)).prod := by
  induction B with
  | nil => simp
  | cons p B ih =>
    rw [List.map_cons,List.prod_cons]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (hb p (List.mem_cons_self ..)))
      (ih (fun b h => hb b (List.mem_cons_of_mem _ h)))

theorem gain_budget {B : List ℕ} {t D : ℝ} {q : ℕ} (haxes : AxisEstimates theta D)
    (hB : Allowed (fraction theta) B) (hq : peak B ≤ q)
    (ht : 0 < t) (ht' : gainFactor * t * D ≤ 1) :
    gainFactor * (t * (B.prod : ℝ)) ≤
      ((B.map (fun b => (b-1 : ℕ))).prod : ℝ) * Real.log (2 * (q : ℝ)) := by
  let d := (B.map (fun b => (b-1 : ℕ))).prod
  have hd : (0 : ℝ) < d := by
    exact_mod_cast (show 0 < d from rank_product_pos (hB.axes (half_lt_fraction theta_pos)))
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (peak_pos B).trans hq
  have hl : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hr := (div_le_iff₀ hd).mp (haxes B hB q hq).2
  calc
    _ = gainFactor * t * (B.prod : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ gainFactor * t * (D * Real.log (2 * (q : ℝ)) * d) :=
      mul_le_mul_of_nonneg_left hr (mul_pos gainFactor_pos ht).le
    _ = gainFactor * t * D * (d * Real.log (2 * (q : ℝ))) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hd.le hl) ht'

theorem run_axisRank [Module.Free ℤ M.G] [Module.Finite ℤ M.G] (B : List ℕ) :
    AxisRank (M.run B).a (M.run B).t ((B.map fun p => p-1).prod) := by
  induction B with
  | nil => exact axisRank_one M.a M.t
  | cons p B ih =>
    let := M.run_free B
    let := M.run_finite B
    rw [List.map_cons,List.prod_cons,Nat.mul_comm]
    exact ih.step_all (p-1)

theorem run_doubles [Module.Free ℤ M.G] (B : List ℕ) :
    Doubles (M.run B).G := by
  let := M.run_free B
  intro x y h
  apply smul_right_injective (M.run B).G (r := (2 : ℤ)) (by decide)
  simpa only [two_smul] using h

/-- For any admissible list the first moment on every submodule is
controlled by the axis ratio. The entropy gain then supplies all
finite laws at and above the common threshold. -/
theorem run_gain [Module.Free ℤ M.G] [Module.Finite ℤ M.G]
    {D t : ℝ} (haxes : AxisEstimates theta D)
    (ht : 0 < t) (ht' : t ≤ 1/8) (hsmall : gainFactor * t * D ≤ 1)
    (hsum : (∑ i, M.t i) = t) (hgen : AddSubgroup.closure (Set.range M.a) = ⊤)
    {B : List ℕ} (hB : Allowed (fraction theta) B) (gg : GGMT (M.run B).G)
    {q : ℕ} (hq : peak B ≤ q) (hq' : 65536 ≤ q) :
    ForAllLaws (fun x => -Real.log ((M.run B).f x)) q := by
  let := M.run_finite B
  have hb := hB.axes (half_lt_fraction theta_pos)
  refine axisRank_gain (M.run B).a (M.run B).t_pos
    (M.run_half (M.half_of_sum ht' hsum) B) (M.run_generates hgen B)
    (M.run_doubles B) gg (rank_product_pos hb) (M.run_axisRank B) hq' ?_
  rw [M.run_sum (allowed_ne_zero hB), hsum]
  exact gain_budget haxes hB hq ht hsmall

end Unity.Correlation.Model
end
