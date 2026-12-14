import UniformCount.Trial
import UniformCount.ProductAverage
import UniformCount.TallyDecoder

/-!
# Terminal support and its entropy cost

Each observed slot can only come from rows whose prefix matches the tag of
the slot. The anchor exposes the entire prefix table. The support is thus a
product of finite sets. Reindexing each column by its own permutation reduces
the expected sum of logarithms to the average collision count of row prefixes.
-/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset

variable {R K S G C : Type} [Fintype R]

def otherRows (p : R → C) (r : R) : Finset R :=
  univ.filter fun b => b ≠ r ∧ p b = p r

def candidates (a : K) (w : World R K S G C) (i : R × K) : Finset R :=
  univ.filter fun r => w.2 r = tags a w i

lemma candidates_card (a : K) (w : World R K S G C) (i : R × K) :
    (candidates a w i).card = (otherRows w.2 (src a w i)).card + 1 := by
  have he : candidates a w i = insert (src a w i) (otherRows w.2 (src a w i)) := by
    ext r
    have htest : r ∈ candidates a w i ↔ w.2 r = tags a w i :=
      ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
    rw [htest, mem_insert]
    by_cases hr : r = src a w i
    · subst r
      exact iff_of_true rfl (Or.inl rfl)
    · rw [or_iff_right hr]
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, hr, h⟩, fun h => (mem_filter.mp h).2.2⟩
  rw [he, card_insert_of_notMem (by simp [otherRows])]

lemma candidates_bitLog (a : K) (w : World R K S G C) (i : R × K) :
    bitLog (candidates a w i).card ≤ ((otherRows w.2 (src a w i)).card : ℝ) := by
  rw [candidates_card]
  exact (bitLog_mono (Nat.succ_le_of_lt Nat.lt_two_pow_self)).trans
    (le_of_eq (Tally.bitLog_two_pow _))

variable [Fintype K]

def sourceChoices (a : K) (w : World R K S G C) : Finset (R × K → R) :=
  Fintype.piFinset (candidates a w)

theorem sourceChoices_mem [Mul G] (a : K) (z : S → K → G)
    {v w : World R K S G C} (he : obs a z v = obs a z w) :
    src a v ∈ sourceChoices a w := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hp := prefix_eq_of_obs_eq a z he
  have ht : tags a v = tags a w := congrArg Prod.snd he
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [← hp]
  exact congrFun ht i

lemma sum_src (a : K) (w : World R K S G C) (f : R → ℝ) :
    ∑ i : R × K, f (src a w i) = (Fintype.card K : ℝ) * ∑ r, f r := by
  rw [Fintype.sum_prod_type_right]
  have he : ∀ j : K, ∑ r : R, f (src a w (r,j)) = ∑ r, f r := by
    intro j
    by_cases hj : j = a
    · simp [src, hj]
    · simpa only [src, ite_eq_right hj] using Equiv.sum_comp (w.1.2.2 j) f
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul]

lemma sourceChoices_bitLog (a : K) (w : World R K S G C) :
    bitLog (sourceChoices a w).card ≤
      (Fintype.card K : ℝ) * ∑ r, ((otherRows w.2 r).card : ℝ) := by
  rw [sourceChoices, Fintype.card_piFinset, ← sum_src a w (fun r => ((otherRows w.2 r).card : ℝ))]
  have hpos (i : R × K) : ((candidates a w i).card : ℝ) ≠ 0 := by
    rw [candidates_card]
    positivity
  unfold bitLog
  rw [Nat.cast_prod, Real.log_prod (fun i _ => hpos i), sum_div]
  exact sum_le_sum fun i _ => candidates_bitLog a w i

lemma mean_otherRows (R C : Type) [Fintype R] [Fintype C] [Nonempty C] :
    mean (univ : Finset (R → C)) (fun p => ∑ r, ((otherRows p r).card : ℝ)) =
      (Fintype.card R : ℝ) * (Fintype.card R - 1 : ℝ) / Fintype.card C := by
  unfold mean otherRows
  rw [sum_collision_count_eq R C, card_univ]
  have hp : (Fintype.card (R → C) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ hp

variable [Fintype S] [Fintype G] [Fintype C] [Nonempty S] [Nonempty G] [Nonempty C]

lemma mean_prefix_collisions (B R C : Type) [Fintype B] [Nonempty B]
    [Fintype R] [Fintype C] [Nonempty C] :
    mean (univ : Finset (B × (R → C))) (fun w => ∑ r, ((otherRows w.2 r).card : ℝ)) =
      (Fintype.card R : ℝ) * (Fintype.card R - 1 : ℝ) / Fintype.card C := by
  rw [← univ_product_univ, mean_product]
  simp only [mean_otherRows]
  exact mean_const univ_nonempty _

lemma mean_prefix_cost (B R K C : Type) [Fintype B] [Nonempty B]
    [Fintype R] [Fintype K] [Fintype C] [Nonempty C]
    (hc : Fintype.card R ≤ Fintype.card C) :
    mean (univ : Finset (B × (R → C)))
        (fun w => (Fintype.card K : ℝ) * ∑ r, ((otherRows w.2 r).card : ℝ)) ≤
      slotCount R K := by
  have hpos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hle : (Fintype.card R : ℝ) ≤ Fintype.card C := by exact_mod_cast hc
  have hr : (Fintype.card R : ℝ) * (Fintype.card R - 1 : ℝ) / Fintype.card C ≤
      (Fintype.card R : ℝ) := by
    rw [div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (by linarith only [hle]) (Nat.cast_nonneg _)
  rw [mean_const_mul, mean_prefix_collisions B R C]
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (Fintype.card K))).trans_eq
    (mul_comm (Fintype.card K : ℝ) (Fintype.card R : ℝ))

theorem mean_sourceChoices_le (R S G C : Type) [Fintype R] [Fintype S] [Fintype G]
    [Fintype C] [Nonempty S] [Nonempty G] [Nonempty C]
    (a : K) (hc : Fintype.card R ≤ Fintype.card C) :
    mean (univ : Finset (World R K S G C)) (fun w => bitLog (sourceChoices a w).card) ≤
      slotCount R K := by
  apply le_trans _ (mean_prefix_cost (Base R K S G) R K C hc)
  exact mean_mono fun w _ => sourceChoices_bitLog a w

theorem cond_src_le [Mul G] (R C : Type) [Fintype R] [Fintype C] [Nonempty C]
    (a : K) (z : S → K → G) (hc : Fintype.card R ≤ Fintype.card C) :
    UniformCount.cond (univ : Finset (World R K S G C)) (src a) (obs a z) ≤ slotCount R K := by
  refine (cond_le_mean_bitLog_of_support (sourceChoices a) ?_).trans
    (mean_sourceChoices_le R S G C a hc)
  exact fun _ _ _ _ he => sourceChoices_mem a z he

end UniformCount.Trial
