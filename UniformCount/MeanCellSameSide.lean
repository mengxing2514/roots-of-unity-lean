import UniformCount.MeanCellMajority
import UniformCount.ProductAverage

/-! Common left multiplication leaves the target unchanged, so conditioning on
the distinguished coordinate does not alter its majority. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {I G α : Type} [Fintype I] [DecidableEq I] [Fintype G]

theorem mean_update_average [Nonempty G] (a : I) (f : (I → G) → ℝ) :
    mean Finset.univ (fun t : G =>
      mean Finset.univ (fun Z => f (Function.update Z a t))) = mean Finset.univ f := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsum (F : (I → G) → ℝ) (c : ℝ) : (∑ Z, F Z / c) = (∑ Z, F Z) / c := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [mean_comm]
  unfold mean
  rw [hsum, Finset.card_univ (α := G), sum_update_coordinate_eq a f,
    mul_div_cancel_left₀ _ hG.ne']

variable [Group G]

theorem mean_update_of_invariant (a : I) (f : (I → G) → ℝ)
    (hf : ∀ (c : G) (Z : I → G), f (fun i => c * Z i) = f Z) (t : G) :
    mean Finset.univ (fun Z => f (Function.update Z a t)) = mean Finset.univ f := by
  calc
    _ = mean Finset.univ (fun _ : G =>
        mean Finset.univ (fun Z => f (Function.update Z a t))) :=
      (mean_const Finset.univ_nonempty _).symm
    _ = mean Finset.univ (fun u : G =>
        mean Finset.univ (fun Z => f (Function.update Z a u))) := by
      refine mean_congr fun u _ => ?_
      let c := u * t⁻¹
      let e := (Equiv.refl I).arrowCongr (Equiv.mulLeft c)
      rw [← mean_univ_equiv e (fun Z => f (Function.update Z a u))]
      refine mean_congr fun Z _ => ?_
      have he : Function.update (e Z) a u = (fun i => c * Function.update Z a t i) := by
        funext i
        by_cases hi : i = a
        · simp [hi, c, mul_assoc]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          rfl
      rw [he, hf]
    _ = _ := mean_update_average a f

theorem majorityBit_update_of_invariant (a : I) (f : (I → G) → Bool)
    (hf : ∀ (c : G) (Z : I → G), f (fun i => c * Z i) = f Z) (t : G) :
    majorityBit Finset.univ (fun Z => f (Function.update Z a t)) =
      majorityBit Finset.univ f := by
  have h := mean_update_of_invariant a (fun Z => bitValue (f Z))
    (fun c Z => congrArg bitValue (hf c Z)) t
  unfold majorityBit
  simp only [h]

/-- Keep the distinguished coin and encode every other coin relative to it. -/
private def sideMask (a : I) (D : I → Bool) (i : I) : Bool :=
  if i = a then D a else D i == D a

omit [Fintype I] in
private theorem sideMask_involutive (a : I) : Function.Involutive (sideMask a) := by
  intro D
  funext i
  by_cases hi : i = a
  · simp [sideMask, hi]
  · cases ha : D a <;> cases hd : D i <;> simp [sideMask, hi, ha, hd]

omit [Fintype I] in
private theorem sideMask_agree {a i : I} (D : I → Bool) (hi : i ≠ a)
    (he : sideMask a D i = sideMask a D a) : D i = true := by
  cases hd : D i
  · cases ha : D a <;> simp [sideMask, hi, ha, hd] at he
  · rfl

theorem majority_sameSide_error_le (a : I) (f : (I → G) → Bool)
    (g : (I → Bool) → (I → G) → Bool)
    (hf : ∀ (c : G) (Z : I → G), f (fun i => c * Z i) = f Z)
    (hg : ∀ D Z Z', (∀ i, D i = D a → Z i = Z' i) → g D Z = g D Z') :
    mean Finset.univ (fun Z => if f Z ≠ majorityBit Finset.univ f then (1 : ℝ) else 0) ≤
      4 * mean Finset.univ (fun D => mean Finset.univ (fun Z =>
        if f Z ≠ g D Z then (1 : ℝ) else 0)) := by
  let err := fun D Z => if f Z ≠ g D Z then (1 : ℝ) else 0
  let lhs := fun Z => if f Z ≠ majorityBit Finset.univ f then (1 : ℝ) else 0
  have hfix (t : G) : mean Finset.univ lhs ≤ 4 * mean Finset.univ (fun D =>
      mean Finset.univ (fun Z => err D (Function.update Z a t))) := by
    let ft := fun Z => f (Function.update Z a t)
    let gt := fun D Z => g (sideMask a D) (Function.update Z a t)
    have hread : ReadsRetained gt := by
      intro D Z Z' h
      refine hg _ _ _ fun i he => ?_
      by_cases hi : i = a
      · simp [hi]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact h i (sideMask_agree D hi he)
    have ht := majority_retained_error_le ft gt hread
    have hmaj : majorityBit Finset.univ ft = majorityBit Finset.univ f :=
      majorityBit_update_of_invariant a f hf t
    rw [hmaj] at ht
    have hlhs : ∀ (c : G) (Z : I → G), lhs (fun i => c * Z i) = lhs Z := by
      intro c Z
      simp only [lhs, hf c Z]
    rw [← mean_update_of_invariant a lhs hlhs t,
      ← mean_univ_equiv ((sideMask_involutive a).toPerm (sideMask a))
        (fun D => mean Finset.univ (fun Z => err D (Function.update Z a t)))]
    exact ht
  have hm : mean Finset.univ (fun _ : G => mean Finset.univ lhs) ≤
      mean Finset.univ (fun t => 4 * mean Finset.univ (fun D =>
        mean Finset.univ (fun Z => err D (Function.update Z a t)))) :=
    mean_mono fun t _ => hfix t
  rw [mean_const Finset.univ_nonempty, mean_const_mul, mean_comm] at hm
  have havg (D) := mean_update_average a (err D)
  simp_rw [havg] at hm
  exact hm

/-- The distinguished row may depend on the candidate block. -/
theorem majority_sameSide_count_le (u : Finset α) (a : α → I) (f : α → (I → G) → Bool)
    (g : α → (I → Bool) → (I → G) → Bool)
    (hf : ∀ j ∈ u, ∀ (c : G) (Z : I → G), f j (fun i => c * Z i) = f j Z)
    (hg : ∀ j ∈ u, ∀ D Z Z', (∀ i, D i = D (a j) → Z i = Z' i) → g j D Z = g j D Z') :
    mean Finset.univ (fun Z =>
      ((u.filter (fun j => f j Z ≠ majorityBit Finset.univ (f j))).card : ℝ)) ≤
      4 * mean Finset.univ (fun D => mean Finset.univ (fun Z =>
        ((u.filter (fun j => f j Z ≠ g j D Z)).card : ℝ))) :=
  majority_count_le_of_error _ _ u f g fun j hj =>
    majority_sameSide_error_le (a j) _ _ (hf j hj) (hg j hj)

end
end UniformCount
