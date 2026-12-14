import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the level entropy bounds

The mask probability is exactly `2 ^ (-4 - η*j)`.  A single potential pays
for the weighted first differences and both geometric tails.  All sums
are finite and the assumptions on the costs stop at level `J`.
-/

noncomputable section
namespace UniformCount.Tally

def η : ℝ := 1 / 300000

def maskProb (j : ℕ) : ℝ := (2 : ℝ) ^ (-4 - η * j)

def dyadicAt (t j : ℕ) : ℝ := (2 : ℝ) ^ ((t : ℝ) - (j : ℝ))

def dyadic (j : ℕ) : ℝ := dyadicAt 26 j

lemma dyadicAt_eq (t j : ℕ) : dyadicAt t j = (2 : ℝ)^t / (2 : ℝ)^j := by
  rw [dyadicAt, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]

def weight (j : ℕ) : ℝ := 52000 + 11000 * η * j

lemma eta_pos : 0 < η := by norm_num [η]

lemma maskProb_pos (j : ℕ) : 0 < maskProb j := by
  unfold maskProb
  positivity

lemma maskProb_le (j : ℕ) : maskProb j ≤ 1 / 16 := by
  calc
    maskProb j ≤ (2 : ℝ) ^ (-((4 : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have he := eta_pos
      norm_num
      linarith only [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) j)]
    _ = 1 / 16 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num

/-- A geometric tail bound in one step, using `2^η ≥ 1 + η log 2`. -/
lemma mask_drop (j : ℕ) :
    4 * maskProb j ≤ 1800004 * maskProb j - 1800004 * maskProb (j+1) := by
  have hpow : (1 : ℝ) + 1 / 450000 ≤ (2 : ℝ) ^ η := by
    rw [Real.rpow_def_of_pos (by norm_num), η]
    linarith only [Real.add_one_le_exp (Real.log 2 * (1 / 300000)), Real.log_two_gt_d9]
  have hr : maskProb j = maskProb (j+1) * (2 : ℝ) ^ η := by
    unfold maskProb
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have he := mul_le_mul_of_nonneg_left hpow (maskProb_pos (j+1)).le
  rw [← hr] at he
  linarith only [he]

private def dyadicTail (t j : ℕ) : ℝ := (8 + 2 * η * (j+1 : ℝ)) * dyadicAt t j

private lemma dyadic_drop (t j : ℕ) :
    (4 + η * j) * dyadicAt t j = dyadicTail t j - dyadicTail t (j+1) := by
  have hr : dyadicAt t j = dyadicAt t (j+1) * 2 := by
    unfold dyadicAt
    calc
      _ = (2 : ℝ) ^ (((t : ℝ) - ((j+1 : ℕ) : ℝ)) + 1) := by
        congr 1
        push_cast
        ring
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  unfold dyadicTail
  rw [hr]
  push_cast
  ring

/-- Three adjacent values package all three shifts of the entropy difference. -/
def triple (h : ℕ → ℝ) (j : ℕ) : ℝ := 3 * h (j-1) + 4 * h j + h (j+1)

private lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight η
  positivity

private lemma weighted_drop {h : ℕ → ℝ} (hanti : Antitone h) (j : ℕ) {e : ℝ}
    (he : e ≤ 3 * (h (j-1) - h j) + 4 * (h j - h (j+1)) + (h (j+1) - h (j+2))) :
    weight j * e ≤ weight j * triple h j - weight (j+1) * triple h (j+1) +
      (22 / 75) * h j := by
  have hd : e ≤ triple h j - triple h (j+1) := by
    simp only [triple, Nat.add_sub_cancel]
    linarith only [he]
  have ht : triple h (j+1) ≤ 8 * h j := by
    simp only [triple, Nat.add_sub_cancel]
    linarith only [hanti (Nat.le_succ j), hanti (Nat.le_add_right j 2)]
  have hw : weight (j+1) = weight j + 11 / 300 := by
    unfold weight η
    push_cast
    ring
  rw [hw]
  linarith only [mul_le_mul_of_nonneg_left hd (weight_nonneg j), ht]

private def budget (t : ℕ) (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  weight j * triple h j + dyadicTail t j + 1800004 * maskProb j

private lemma budget_nonneg (t : ℕ) {h : ℕ → ℝ} (h0 : ∀ i, 0 ≤ h i) (j : ℕ) :
    0 ≤ budget t h j := by
  have hw := weight_nonneg j
  have hp := maskProb_pos j
  have he := eta_pos
  have ht : 0 ≤ triple h j := by
    unfold triple
    linarith only [h0 (j-1), h0 j, h0 (j+1)]
  unfold budget dyadicTail dyadicAt
  positivity

private lemma prefix_le {h : ℕ → ℝ} (h1 : ∀ i, h i ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, h j ≤ (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) h 1 (fun i _ => h1 i)

private lemma initial_budget (t : ℕ) {h : ℕ → ℝ} (h1 : ∀ i, h i ≤ 1) :
    (53 / 75) * (∑ j ∈ Finset.range t, h j) + budget t h t ≤ 529000 + 2 * t := by
  have ht : triple h t ≤ 8 := by
    unfold triple
    linarith only [h1 (t-1), h1 t, h1 (t+1)]
  have hw := mul_le_mul_of_nonneg_left ht (weight_nonneg t)
  unfold budget dyadicTail
  rw [show dyadicAt t t = 1 by simp [dyadicAt]]
  unfold weight η at hw ⊢
  linarith only [hw, prefix_le h1 t, maskProb_le t, Nat.cast_nonneg (α := ℝ) t]

/-- Sum the normalized mask inequality with the three first differences of `h`. -/
theorem sum_lt_at {t J : ℕ} {h e : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hanti : Antitone h)
    (hdiff : ∀ j, t ≤ j → j < J →
      e j ≤ 3 * (h (j-1) - h j) + 4 * (h j - h (j+1)) + (h (j+1) - h (j+2)))
    (hstep : ∀ j, t ≤ j → j < J →
      h j ≤ weight j * e j + ((4 + η * j) * dyadicAt t j + 4 * maskProb j)) :
    ∑ j ∈ Finset.range J, h j < 750000 + 3 * t := by
  by_cases hJ : t ≤ J
  · have hb : ∀ n, t ≤ n → n ≤ J →
        (53 / 75) * (∑ j ∈ Finset.range n, h j) + budget t h n ≤ 529000 + 2 * t := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => initial_budget t h1
      | succ n hn ih =>
        intro hnJ
        have prev := ih (Nat.le_of_succ_le hnJ)
        have hw := weighted_drop hanti n (hdiff n hn hnJ)
        have hm := hstep n hn hnJ
        rw [Finset.sum_range_succ]
        unfold budget at prev ⊢
        linarith only [prev, hw, hm, dyadic_drop t n, mask_drop n]
    linarith only [hb J hJ le_rfl, budget_nonneg t h0 J, Nat.cast_nonneg (α := ℝ) t]
  · have hj : (J : ℝ) < t := by exact_mod_cast lt_of_not_ge hJ
    linarith only [prefix_le h1 J, hj, Nat.cast_nonneg (α := ℝ) t]

/-- Convert the two unnormalized mask costs and (3) into the entropy sum bound.
Here `K` is the expected total node cost, and `d = N*k` is the slot count. -/
theorem sum_lt_of_mask_from {t J : ℕ} {d : ℝ} {h K : ℕ → ℝ}
    (ht : 1 ≤ t) (hd : 0 < d) (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hanti : Antitone h)
    (hK0 : ∀ j, 0 ≤ K j)
    (hK : ∀ j, 1 ≤ j → j ≤ J →
      K j ≤ d * (3 * (h (j-1) - h j) + (h j - h (j+1))))
    (hmask : ∀ j, t ≤ j → j < J →
      d * h j ≤ 180 * K j + 7600 * (K j + K (j+1)) +
        (4 + η * j) * (7600 * (K j + K (j+1)) + 3300 * K j + dyadicAt t j * d) +
        4 * maskProb j * d) :
    ∑ j ∈ Finset.range J, h j < 750000 + 3 * t := by
  refine sum_lt_at (t := t) (e := fun j => (K j + K (j+1)) / d) h0 h1 hanti ?_ ?_
  · intro j hj hjJ
    have hk := hK j (by omega) hjJ.le
    have hk' := hK (j+1) (by omega) hjJ
    rw [Nat.add_sub_cancel] at hk'
    rw [div_le_iff₀ hd]
    linarith only [hk, hk']
  · intro j hj hjJ
    apply le_of_mul_le_mul_left _ hd
    have ha : 0 ≤ η * j := mul_nonneg eta_pos.le (Nat.cast_nonneg j)
    calc
      d * h j ≤ _ := hmask j hj hjJ
      _ ≤ weight j * (K j + K (j+1)) + d * ((4 + η * j) * dyadicAt t j + 4 * maskProb j) := by
        unfold weight
        linarith only [hK0 j, hK0 (j+1), mul_nonneg ha (hK0 j), mul_nonneg ha (hK0 (j+1))]
      _ = d * (weight j * ((K j + K (j+1)) / d) +
          ((4 + η * j) * dyadicAt t j + 4 * maskProb j)) := by
        field_simp

/-- Allow any fixed collision constant `Q`, starting at a level where `Q ≤ 2^t`. -/
theorem sum_lt_of_mask_at {t J : ℕ} {Q d : ℝ} {h K : ℕ → ℝ}
    (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t) (hd : 0 < d)
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hanti : Antitone h)
    (hK0 : ∀ j, 0 ≤ K j)
    (hK : ∀ j, 1 ≤ j → j ≤ J →
      K j ≤ d * (3 * (h (j-1) - h j) + (h j - h (j+1))))
    (hmask : ∀ j, t ≤ j → j < J →
      d * h j ≤ 180 * K j + 7600 * (K j + K (j+1)) +
        (4 + η * j) * (7600 * (K j + K (j+1)) + 3300 * K j + Q / (2 : ℝ)^j * d) +
        4 * maskProb j * d) :
    ∑ j ∈ Finset.range J, h j < 750000 + 3 * t := by
  refine sum_lt_of_mask_from ht hd h0 h1 hanti hK0 hK ?_
  intro j hj hjJ
  have hterm : Q / (2 : ℝ)^j ≤ dyadicAt t j := by
    rw [dyadicAt_eq]
    exact div_le_div_of_nonneg_right hQ (by positivity)
  have hcoef : 0 ≤ 4 + η * j := by unfold η; positivity
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm hd.le) hcoef
  linarith only [hmask j hj hjJ, hu]

/-- The original numerical specialization, with normalized costs. -/
theorem sum_lt {J : ℕ} {h e : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hanti : Antitone h)
    (hdiff : ∀ j, 26 ≤ j → j < J →
      e j ≤ 3 * (h (j-1) - h j) + 4 * (h j - h (j+1)) + (h (j+1) - h (j+2)))
    (hstep : ∀ j, 26 ≤ j → j < J →
      h j ≤ weight j * e j + ((4 + η * j) * dyadic j + 4 * maskProb j)) :
    ∑ j ∈ Finset.range J, h j < 800000 := by
  exact lt_trans (sum_lt_at (t := 26) h0 h1 hanti hdiff hstep) (by norm_num)

/-- The original numerical specialization, with both unnormalized mask costs. -/
theorem sum_lt_of_mask {J : ℕ} {d : ℝ} {h K : ℕ → ℝ}
    (hd : 0 < d)
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hanti : Antitone h)
    (hK0 : ∀ j, 0 ≤ K j)
    (hK : ∀ j, 1 ≤ j → j ≤ J →
      K j ≤ d * (3 * (h (j-1) - h j) + (h j - h (j+1))))
    (hmask : ∀ j, 26 ≤ j → j < J →
      d * h j ≤ 180 * K j + 7600 * (K j + K (j+1)) +
        (4 + η * j) * (7600 * (K j + K (j+1)) + 3300 * K j + dyadic j * d) +
        4 * maskProb j * d) :
    ∑ j ∈ Finset.range J, h j < 800000 := by
  exact lt_trans (sum_lt_of_mask_from (t := 26) (by decide) hd h0 h1 hanti hK0 hK hmask)
    (by norm_num)

end UniformCount.Tally
