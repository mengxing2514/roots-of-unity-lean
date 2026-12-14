import UniformCount.MeanCell

/-! A predictor using an independent half of the coordinates incurs at least
half the variance as mean square error. The proof couples complementary masks. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {Γ I G α : Type}

theorem mean_univ_equiv {Ω : Type} [Fintype Γ] [Fintype Ω] (e : Γ ≃ Ω) (f : Ω → ℝ) :
    mean Finset.univ (fun w => f (e w)) = mean Finset.univ f := by
  unfold mean
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_congr e,
    Fintype.sum_equiv e (fun w => f (e w)) f (fun _ => rfl)]

theorem mean_sq_sub_mean {s : Finset Γ} (hs : s.Nonempty) (f : Γ → ℝ) :
    mean s (fun w => (f w - mean s f) ^ 2) =
      mean s (fun w => f w ^ 2) - mean s f ^ 2 := by
  calc
    _ = mean s (fun w => f w ^ 2 - (2 * mean s f) * f w + mean s f ^ 2) :=
      mean_congr fun _ _ => by ring
    _ = _ := by
      rw [mean_add, mean_sub, mean_const_mul, mean_const hs]
      ring

/-- Two uncorrelated predictions together incur at least the variance of the target. -/
theorem variance_le_two_errors {s : Finset Γ} (hs : s.Nonempty) (f g h : Γ → ℝ)
    (hind : mean s (fun w => g w * h w) = mean s g * mean s h) :
    mean s (fun w => (f w - mean s f) ^ 2) ≤
      mean s (fun w => (f w - g w) ^ 2) + mean s (fun w => (f w - h w) ^ 2) := by
  have aux : mean s (fun w => (f w - g w - h w) ^ 2) =
      mean s (fun w => (f w - g w) ^ 2) + mean s (fun w => (f w - h w) ^ 2) -
      mean s (fun w => f w ^ 2) + 2 * mean s (fun w => g w * h w) := by
    rw [← mean_const_mul, ← mean_add, ← mean_sub, ← mean_add]
    exact mean_congr fun _ _ => by ring
  have hsq : 0 ≤ mean s (fun w =>
      (f w - g w - h w - mean s (fun u => f u - g u - h u)) ^ 2) :=
    mean_nonneg fun _ _ => sq_nonneg _
  rw [mean_sq_sub_mean hs (fun w => f w - g w - h w), aux, hind, mean_sub, mean_sub] at hsq
  rw [mean_sq_sub_mean hs]
  linarith only [hsq, sq_nonneg (mean s f - mean s g), sq_nonneg (mean s f - mean s h)]

/-- The prediction may use the mask itself and the coordinates where the mask is true. -/
def ReadsRetained (g : (I → Bool) → (I → G) → α) : Prop :=
  ∀ D Z Z', (∀ i, D i = true → Z i = Z' i) → g D Z = g D Z'

private def spliceRows (D : I → Bool) (Z W : I → G) (i : I) : G :=
  if D i then Z i else W i

variable [Fintype I] [DecidableEq I] [Fintype G] [Nonempty G]

/-- Taking one side from each of two independent samples preserves the uniform law. -/
private theorem mean_spliceRows (D : I → Bool) (f : (I → G) → ℝ) :
    mean Finset.univ (fun Z => mean Finset.univ (fun W => f (spliceRows D Z W))) =
      mean Finset.univ f := by
  let swap : ((I → G) × (I → G)) → (I → G) × (I → G) :=
    fun p => (spliceRows D p.1 p.2, spliceRows D p.2 p.1)
  have hinv : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> cases h : D i <;> simp [swap, spliceRows, h]
  have h := mean_univ_equiv (hinv.toPerm swap) (fun p => f p.1)
  rw [← Finset.univ_product_univ, mean_product, mean_product] at h
  simp only [mean_const Finset.univ_nonempty] at h
  exact h

theorem mean_retained_independent (g : (I → Bool) → (I → G) → ℝ) (hg : ReadsRetained g)
    (D : I → Bool) :
    mean Finset.univ (fun Z => g D Z * g (fun i => !(D i)) Z) =
      mean Finset.univ (g D) * mean Finset.univ (g (fun i => !(D i))) := by
  rw [← mean_spliceRows D (fun Z => g D Z * g (fun i => !(D i)) Z)]
  calc
    _ = mean Finset.univ (fun Z =>
        mean Finset.univ (fun W => g D Z * g (fun i => !(D i)) W)) := by
      refine mean_congr fun Z _ => mean_congr fun W _ => ?_
      have h₁ := hg D (spliceRows D Z W) Z fun i hi => by simp [spliceRows, hi]
      have h₂ := hg (fun i => !(D i)) (spliceRows D Z W) W fun i hi => by
        have hd : D i = false := by simpa using hi
        simp [spliceRows, hd]
      rw [h₁, h₂]
    _ = _ := by
      simp_rw [mean_const_mul]
      rw [mean_mul_const]

theorem mean_retained_variance_le (f : (I → G) → ℝ)
    (g : (I → Bool) → (I → G) → ℝ) (hg : ReadsRetained g) :
    mean Finset.univ (fun Z => (f Z - mean Finset.univ f) ^ 2) ≤
      2 * mean Finset.univ (fun D =>
        mean Finset.univ (fun Z => (f Z - g D Z) ^ 2)) := by
  let flip : (I → Bool) → (I → Bool) := fun D i => !(D i)
  have hinv : Function.Involutive flip := by
    intro D
    funext i
    exact Bool.not_not _
  let err := fun D => mean Finset.univ (fun Z => (f Z - g D Z) ^ 2)
  have havg : mean Finset.univ (fun _ : I → Bool =>
      mean Finset.univ (fun Z => (f Z - mean Finset.univ f) ^ 2)) ≤
      mean Finset.univ (fun D => err D + err (flip D)) := by
    exact mean_mono fun D _ => variance_le_two_errors Finset.univ_nonempty f
      (g D) (g (flip D)) (mean_retained_independent g hg D)
  have hflip : mean Finset.univ (fun D => err (flip D)) = mean Finset.univ err :=
    mean_univ_equiv (hinv.toPerm flip) err
  rw [mean_const Finset.univ_nonempty, mean_add, hflip, ← two_mul] at havg
  exact havg

end
end UniformCount
