module

public import UnityRelations.MomentInductionGridOrbit
public import UnityRelations.EntropyGainPermutation
public import UnityRelations.RectangleEntropy

@[expose] public section

/-! A finite family with product weights has log partition function
equal to its entropy minus the mean sum of the entry costs. -/

noncomputable section
namespace Unity.MomentInduction.MatrixSum
open Unity.HeavyRows Unity.EntropyGain Unity.RectangleEntropy Finset

variable {G : Type*} {q : ℕ} {f : G → ℝ} {L θ : ℝ}
  {S : Finset (Mat G q)} {p : Mat G q → ℝ}

def density (f : G → ℝ) (S : Finset (Mat G q)) (Z : Mat G q) : ℝ :=
  weight f Z / ∑ W ∈ S, weight f W

theorem partition_pos (hf : ∀ x, 0 < f x) (hs : S.Nonempty) :
    0 < ∑ Z ∈ S, weight f Z := sum_pos (fun Z _ => weight_pos hf Z) hs

theorem density_law (hf : ∀ x, 0 < f x) (hs : S.Nonempty) : Law S (density f S) := by
  have h := partition_pos hf hs
  refine ⟨fun Z _ => div_pos (weight_pos hf Z) h,?_⟩
  unfold density
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ h.ne'

theorem density_symmetry (f : G → ℝ) (hs : Invariant S) :
    MatrixSymmetry S (density f S) id := by
  intro σ τ Z hZ
  refine ⟨permute σ τ Z,hs σ τ Z hZ,?_,fun _ _ => rfl⟩
  rw [density,density,permute_weight]

theorem log_partition (hf : ∀ x, 0 < f x) (hs : S.Nonempty) :
    Real.log (∑ Z ∈ S, weight f Z) =
      entropy S (density f S) - mean S (density f S) (cost f) := by
  let W := ∑ Z ∈ S, weight f Z
  have hw : 0 < W := partition_pos hf hs
  have hi : entropy S (density f S) = ∑ Z ∈ S,
      (density f S Z * Real.log W + density f S Z * cost f Z) := by
    apply sum_congr rfl
    intro Z _
    change density f S Z * -Real.log (weight f Z / W) = _
    rw [Real.log_div (weight_pos hf Z).ne' hw.ne',log_weight hf]
    ring
  rw [hi,sum_add_distrib,← sum_mul,(density_law hf hs).total,one_mul,mean,add_sub_cancel_right]

theorem mean_cost (f : G → ℝ) (i₀ : Fin q) (h : MatrixSymmetry S p id) :
    mean S p (cost f) =
      (q : ℝ)^2 * mean S p (fun Z => -Real.log (f (Z i₀ i₀))) := by
  calc
    _ = ∑ i, ∑ j, mean S p (fun Z => -Real.log (f (Z i j))) := by
      simp only [mean,cost,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ _i : Fin q, ∑ _j : Fin q, mean S p (fun Z => -Real.log (f (Z i₀ i₀))) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        matrix_mean i₀ S p id Function.injective_id.injOn h (fun x => -Real.log (f x)) i j
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← sq]

theorem mean_lower (i₀ : Fin q) (h : MatrixSymmetry S p id) (hl : Law S p)
    (hc : ∀ Z ∈ S, (q : ℝ)^2 * (L/4) ≤ cost f Z) :
    L/4 ≤ mean S p (fun Z => -Real.log (f (Z i₀ i₀))) := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (q : ℝ)^2)
  rw [← mean_cost f i₀ h]
  calc
    _ = ∑ Z ∈ S, p Z * ((q : ℝ)^2 * (L/4)) := by rw [← sum_mul,hl.total,one_mul]
    _ ≤ _ := sum_le_sum fun Z hZ => mul_le_mul_of_nonneg_left (hc Z hZ) (hl.pos Z hZ).le

variable [AddCommGroup G]

/-- The finite entropy statement specialized to actual matrices. -/
def LawEstimate (f : G → ℝ) (q : ℕ) (θ : ℝ) : Prop :=
  ∀ (i₀ : Fin q) (S : Finset (Mat G q)) (p : Mat G q → ℝ), Law S p →
    (∀ Z ∈ S, Rect Z) → MatrixSymmetry S p id →
    let s := mean S p (fun Z => -Real.log (f (Z i₀ i₀)))
    entropy S p - (q : ℝ)^2 * s ≤
      2 * (q : ℝ) * Real.log (1 + moment f (momentOrder q θ)) - θ/5 * (q : ℝ)^2 * s

/-- Passing from the entropy bound to a finite weighted sum. The empty
family is handled without normalizing its mass. -/
theorem LawEstimate.finite (he : LawEstimate f q θ) (hθ : 0 ≤ θ)
    (i₀ : Fin q) (hf : ∀ x, 0 < f x) (L : ℝ) :
    FiniteBound f q L (Real.exp (2 * (q : ℝ) * Real.log (1 + moment f (momentOrder q θ)) -
      θ/5 * (q : ℝ)^2 * (L/4))) := by
  intro S hinv hr hc
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [sum_empty]
    exact (Real.exp_pos _).le
  have hl := density_law hf hs
  have hp := density_symmetry f hinv
  apply (Real.log_le_iff_le_exp (partition_pos hf hs)).mp
  rw [log_partition hf hs,mean_cost f i₀ hp]
  exact (he i₀ S _ hl hr hp).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (mean_lower i₀ hp hl hc) (by positivity)) _)

end Unity.MomentInduction.MatrixSum
end
