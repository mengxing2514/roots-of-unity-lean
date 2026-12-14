import UniformCount.MeanCellVariance

/-! Majority prediction for a finite family of indicator functions. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {Γ I G α : Type}

def bitValue (b : Bool) : ℝ := if b then 1 else 0

/-- A tie is resolved as false so mutually exclusive events cannot both be selected. -/
def majorityBit (s : Finset Γ) (f : Γ → Bool) : Bool :=
  decide ((1 : ℝ) / 2 < mean s (fun w => bitValue (f w)))

theorem majorityBit_incompatible {s : Finset Γ} (hs : s.Nonempty) {f g : Γ → Bool}
    (h : ∀ w ∈ s, f w = true → g w = false) (hf : majorityBit s f = true) :
    majorityBit s g = false := by
  have hsum : mean s (fun w => bitValue (f w) + bitValue (g w)) ≤
      mean s (fun _ => 1) := by
    refine mean_mono fun w hw => ?_
    cases hc : f w
    · cases g w <;> norm_num [bitValue]
    · rw [h w hw hc]
      norm_num [bitValue]
  rw [mean_add, mean_const hs] at hsum
  rw [majorityBit, decide_eq_true_eq] at hf
  rw [majorityBit, decide_eq_false_iff_not, not_lt]
  linarith

theorem majority_error_le_twice_variance {s : Finset Γ} (hs : s.Nonempty) (f : Γ → Bool) :
    mean s (fun w => if f w ≠ majorityBit s f then (1 : ℝ) else 0) ≤
      2 * mean s (fun w => (bitValue (f w) - mean s (fun v => bitValue (f v))) ^ 2) := by
  have hsq : mean s (fun w => bitValue (f w) ^ 2) = mean s (fun w => bitValue (f w)) :=
    mean_congr fun w _ => by cases f w <;> simp [bitValue]
  rw [mean_sq_sub_mean hs (fun w => bitValue (f w)), hsq]
  by_cases hp : (1 : ℝ) / 2 < mean s (fun w => bitValue (f w))
  · have hmaj : majorityBit s f = true := by
      rw [majorityBit, decide_eq_true_eq]
      exact hp
    have herr : mean s (fun w => if f w ≠ majorityBit s f then (1 : ℝ) else 0) =
        1 - mean s (fun w => bitValue (f w)) := by
      calc
        _ = mean s (fun w => 1 - bitValue (f w)) :=
          mean_congr fun w _ => by cases f w <;> simp [hmaj, bitValue]
        _ = _ := by rw [mean_sub, mean_const hs]
    rw [herr]
    have hle : mean s (fun w => bitValue (f w)) ≤ mean s (fun _ => 1) :=
      mean_mono fun w _ => by cases f w <;> simp [bitValue]
    rw [mean_const hs] at hle
    linarith only [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hle)]
  · have hmaj : majorityBit s f = false := by
      rw [majorityBit, decide_eq_false_iff_not]
      exact hp
    have herr : mean s (fun w => if f w ≠ majorityBit s f then (1 : ℝ) else 0) =
        mean s (fun w => bitValue (f w)) :=
      mean_congr fun w _ => by cases f w <;> simp [hmaj, bitValue]
    rw [herr]
    have hnonneg : 0 ≤ mean s (fun w => bitValue (f w)) :=
      mean_nonneg fun w _ => by cases f w <;> simp [bitValue]
    linarith only [mul_nonneg hnonneg (sub_nonneg.mpr (le_of_not_gt hp))]

variable [Fintype I] [DecidableEq I] [Fintype G] [Nonempty G]

theorem majority_retained_error_le (f : (I → G) → Bool)
    (g : (I → Bool) → (I → G) → Bool) (hg : ReadsRetained g) :
    mean Finset.univ (fun Z => if f Z ≠ majorityBit Finset.univ f then (1 : ℝ) else 0) ≤
      4 * mean Finset.univ (fun D => mean Finset.univ (fun Z =>
        if f Z ≠ g D Z then (1 : ℝ) else 0)) := by
  let f' := fun Z => bitValue (f Z)
  let g' := fun D Z => bitValue (g D Z)
  have hg' : ReadsRetained g' := fun D Z Z' h => congrArg bitValue (hg D Z Z' h)
  have hvar := mean_retained_variance_le f' g' hg'
  have hsq : mean Finset.univ (fun D => mean Finset.univ (fun Z => (f' Z - g' D Z) ^ 2)) =
      mean Finset.univ (fun D => mean Finset.univ (fun Z =>
        if f Z ≠ g D Z then (1 : ℝ) else 0)) := by
    refine mean_congr fun D _ => mean_congr fun Z _ => ?_
    dsimp [f', g']
    cases f Z <;> cases g D Z <;> norm_num [bitValue]
  rw [hsq] at hvar
  refine (majority_error_le_twice_variance Finset.univ_nonempty f).trans ?_
  change 2 * mean Finset.univ (fun Z => (f' Z - mean Finset.univ f') ^ 2) ≤ _
  linarith only [hvar]

/-- Summation of the individual prediction errors counts the mistaken indices. -/
theorem majority_count_le_of_error {Ω Δ : Type} (s : Finset Ω) (t : Finset Δ)
    (u : Finset α) (f : α → Ω → Bool) (g : α → Δ → Ω → Bool)
    (h : ∀ j ∈ u, mean s (fun Z => if f j Z ≠ majorityBit s (f j) then (1 : ℝ) else 0) ≤
      4 * mean t (fun D => mean s (fun Z => if f j Z ≠ g j D Z then (1 : ℝ) else 0))) :
    mean s (fun Z => ((u.filter (fun j => f j Z ≠ majorityBit s (f j))).card : ℝ)) ≤
      4 * mean t (fun D => mean s (fun Z =>
        ((u.filter (fun j => f j Z ≠ g j D Z)).card : ℝ))) := by
  simp_rw [← Finset.sum_boole, mean_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem majority_retained_count_le (u : Finset α) (f : α → (I → G) → Bool)
    (g : α → (I → Bool) → (I → G) → Bool) (hg : ∀ j ∈ u, ReadsRetained (g j)) :
    mean Finset.univ (fun Z =>
      ((u.filter (fun j => f j Z ≠ majorityBit Finset.univ (f j))).card : ℝ)) ≤
      4 * mean Finset.univ (fun D => mean Finset.univ (fun Z =>
        ((u.filter (fun j => f j Z ≠ g j D Z)).card : ℝ))) :=
  majority_count_le_of_error _ _ u f g fun j hj => majority_retained_error_le _ _ (hg j hj)

end
end UniformCount
