import UniformCount.TallyMask

/-! The independent reference measure on finite binary masks. -/

noncomputable section
namespace UniformCount.Tally

open Real

variable {ι : Type} [Fintype ι]

def ones (x : ι → Bool) : ℝ := ∑ i : ι, if x i then (1 : ℝ) else 0

lemma ones_eq_card (x : ι → Bool) :
    ones x = ((Finset.univ.filter fun i => x i = true).card : ℝ) := by
  simp [ones]

lemma ones_nonneg (x : ι → Bool) : 0 ≤ ones x := by
  rw [ones_eq_card]
  positivity

lemma ones_le (x : ι → Bool) : ones x ≤ (Fintype.card ι : ℝ) := by
  rw [ones_eq_card]
  exact_mod_cast Finset.card_le_univ _

def bitMass (j : ℕ) (b : Bool) : ℝ := if b then maskProb j else 1 - maskProb j

def maskMass (j : ℕ) (x : ι → Bool) : ℝ := ∏ i, bitMass j (x i)

lemma bitMass_pos (j : ℕ) (b : Bool) : 0 < bitMass j b := by
  cases b
  · exact sub_pos.mpr (maskProb_lt_one j)
  · exact maskProb_pos j

lemma maskMass_pos (j : ℕ) (x : ι → Bool) : 0 < maskMass j x :=
  Finset.prod_pos fun i _ => bitMass_pos j (x i)

lemma maskMass_sum [DecidableEq ι] (j : ℕ) :
    ∑ x : ι → Bool, maskMass j x = 1 := by
  have hbit : ∑ b : Bool, bitMass j b = 1 := by
    rw [Fintype.sum_bool]
    simp [bitMass]
  rw [Fintype.sum_bool] at hbit
  simpa [maskMass, hbit] using
    (Fintype.prod_sum (κ := fun _ : ι => Bool) (fun _ b => bitMass j b)).symm

lemma maskMass_log (j : ℕ) (x : ι → Bool) :
    -logb 2 (maskMass j x) =
      -ones x * logb 2 (maskProb j) -
      ((Fintype.card ι : ℝ) - ones x) * logb 2 (1 - maskProb j) := by
  rw [maskMass, logb_prod _ _ (fun i _ => (bitMass_pos j (x i)).ne')]
  have h : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
  unfold ones
  rw [h, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> simp [bitMass]

lemma maskMass_price (j : ℕ) (x : ι → Bool) :
    -logb 2 (maskMass j x) ≤ (4 + η * j) * ones x + 2 * (Fintype.card ι : ℝ) * maskProb j := by
  rw [maskMass_log]
  exact mask_cross_entropy j (ones_nonneg x) (ones_le x) le_rfl

end UniformCount.Tally
