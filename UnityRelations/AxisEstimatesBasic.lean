module

public import UnityRelations.AxisModelRank
public import UnityRelations.CorrelationInitial
public import UnityRelations.HeavyRowsHolder
public import UnityRelations.MomentInduction
public import UnityRelations.EntropyGainRectangle

/-!
# Initial estimates on the model of a list of axes

The total label weight is multiplied by the length of each appended
axis. The maximum away from zero is bounded by the row Hölder estimate.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model
open Unity.HeavyRows Unity.MomentInsertion Unity.MomentInduction
open Unity.MergedAxes Unity.EntropyGain
open scoped Classical
variable (M : Model)

theorem step_sum (d : ℕ) : (∑ i, (M.step d).t i) = ((d+1 : ℕ) : ℝ) * ∑ i, M.t i := by
  change (∑ i : Fin (d+1) × M.ι, M.t i.2) = _
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem run_sum {B : List ℕ} (hB : 0 ∉ B) :
    (∑ i, (M.run B).t i) = (∑ i, M.t i) * B.prod := by
  induction B with
  | nil => rw [List.prod_nil,Nat.cast_one,mul_one]; rfl
  | cons p B ih =>
    have hp : p ≠ 0 := fun h => hB (by simp [h])
    have hb : 0 ∉ B := fun h => hB (List.mem_cons_of_mem _ h)
    rw [run, step_sum, ih hb, Nat.sub_add_cancel (Nat.pos_of_ne_zero hp),
      List.prod_cons, Nat.cast_mul]
    ring

theorem run_half (hh : ∀ i, M.t i ≤ 1/2) (B : List ℕ) :
    ∀ i, (M.run B).t i ≤ 1/2 := by
  induction B with
  | nil => exact hh
  | cons p B ih =>
    rw [run]
    exact fun i => ih i.2

theorem half_of_sum {t : ℝ} (ht : t ≤ 1/8) (hsum : (∑ i, M.t i) = t) :
    ∀ i, M.t i ≤ 1/2 := by
  intro i
  have h := Finset.single_le_sum (f := M.t) (fun j _ => M.t_nonneg j) (Finset.mem_univ i)
  linarith only [h,ht,hsum]

theorem allowed_ne_zero {B : List ℕ} (hB : Allowed (fraction theta) B) : 0 ∉ B := by
  intro h
  exact (by decide : ¬(2 ≤ (0 : ℕ))) (hB.axes (half_lt_fraction theta_pos) 0 h)

theorem run_moment_bound {t : ℝ} (ht : t ≤ 1/8) (hsum : (∑ i, M.t i) = t)
    {B : List ℕ} (hB : 0 ∉ B) {p : ℕ} (hp : 0 < p) :
    M.moments.E B p ≤ (Real.exp (4*t*(B.prod : ℝ)) - 1)^p := by
  rw [M.moments_E hB hp]
  have h := moment_le_exp (M.run B).a (M.run B).t_nonneg
    (M.run_half (M.half_of_sum ht hsum) B) hp
  rw [M.run_sum hB, hsum, ← mul_assoc] at h
  exact h

theorem run_moment_mono {B : List ℕ} (hB : 0 ∉ B) {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    M.moments.E B s ≤ M.moments.E B r := by
  rw [M.moments_E hB (hr.trans_le hrs), M.moments_E hB hr]
  exact moment_mono (M.run B).a (M.run B).t_nonneg (M.run B).t_lt_one hr hrs

theorem peakValue_empty : M.peakValue [] ≤ M.moments.E [] 1 := by
  refine M.peakValue_le [] (M.moments.nonneg [] 1) (fun x hx => ?_)
  rw [M.moments_E (by simp : 0 ∉ ([] : List ℕ)) zero_lt_one]
  have hf := (M.run []).normal
  have h := hf.sum_off (p := 1) zero_lt_one ({x} : Finset (M.run []).G)
    id Function.injective_id (fun i hi => by simpa [Finset.mem_singleton.mp hi] using hx)
  simpa only [Finset.sum_singleton, id_eq, pow_one] using h

theorem peakValue_holder {B : List ℕ} (hB : 0 ∉ B) {d : ℕ} (hd : 0 < d) :
    M.peakValue (d :: B) ≤ 2 * M.moments.E B d ^ (1/(d : ℝ)) *
      (1 + M.moments.E B d) ^ (((d : ℝ)-1)/d) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [M.moments_E hB hd]
  have hf := (M.run B).normal
  have hn := moment_nonneg hf (k+1)
  refine M.peakValue_le _ (by positivity) ?_
  intro y hy
  change (M.run ((k+1) :: B)).f (y : Fin k → (M.run B).G) ≤ _
  refine le_trans (le_of_eq (M.run_cons_f B k y)) ?_
  exact (div_le_self (R_nonneg hf y) (le_add_of_nonneg_right hn)).trans
    (Unity.HeavyRows.holder hf y hy)

end Unity.Correlation.Model
end
