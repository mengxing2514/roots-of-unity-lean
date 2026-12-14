import UniformCount.DenseMeasureMoment
import UniformCount.LocalPFRJoint

/-! Joint recovery of the bits from their complex sum and the rounded records. -/

noncomputable section
namespace UniformCount.Dense
open Finset
open scoped Classical

variable {ι A : Type}

def bitDiff (x y : ι → Bool) (i : ι) : ℤ :=
  (if x i then 1 else 0) - (if y i then 1 else 0)

theorem bitDiff_ne {x y : ι → Bool} (hne : x ≠ y) : bitDiff x y ≠ 0 := by
  intro h
  apply hne
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp [bitDiff, hx, hy] at hi ⊢

variable [Fintype ι]

theorem evalZ_bitDiff (v : ι → ℂ) (x y : ι → Bool) :
    evalZ v (bitDiff x y) = evalBits v x - evalBits v y := by
  rw [evalBits, evalBits, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [bitDiff, hx, hy]

theorem readZ_bitDiff (b : ι → ℝ) (x y : ι → Bool) :
    readZ b (bitDiff x y) = centredRead b x - centredRead b y := by
  rw [centredRead, centredRead, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [bitDiff, centredBit, hx, hy] <;> ring

theorem readZ_lt_of_same_record {b : ι → ℝ} {x y : ι → Bool}
    (he : roundedRead b x = roundedRead b y) :
    |readZ b (bitDiff x y)| < 1 := by
  rw [readZ_bitDiff]
  have hx := Int.floor_le (centredRead b x + 1/2)
  have hx' := Int.lt_floor_add_one (centredRead b x + 1/2)
  have hy := Int.floor_le (centredRead b y + 1/2)
  have hy' := Int.lt_floor_add_one (centredRead b y + 1/2)
  unfold roundedRead at he
  rw [he] at hx hx'
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem sum_record_injective (v : ι → ℂ) (b : A → ι → ℝ) (h : Separates v b) :
    Function.Injective (fun x => (evalBits v x, fun a => roundedRead (b a) x)) := by
  intro x y he
  have hv : evalZ v (bitDiff x y) = 0 := by
    rw [evalZ_bitDiff]
    exact sub_eq_zero.mpr (congrArg Prod.fst he)
  by_contra hxy
  obtain ⟨a, ha⟩ := h (bitDiff x y) hv (bitDiff_ne hxy)
  exact (not_lt.mpr ha) (readZ_lt_of_same_record (congrFun (congrArg Prod.snd he) a))

theorem bool_word_bitLog (ι : Type) [Fintype ι] [DecidableEq ι] :
    bitLog (Fintype.card (ι → Bool)) = (Fintype.card ι : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Fintype.card_fun, Fintype.card_bool, bitLog, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, mul_div_cancel_right₀ _ h2.ne']

theorem bits_le_sum_entropy_add_records [Fintype A]
    (v : ι → ℂ) (b : A → ι → ℝ) (h : Separates v b) :
    (Fintype.card ι : ℝ) ≤ ent univ (evalBits v) + ∑ a, ent univ (roundedRead (b a)) := by
  let r : (ι → Bool) → A → ℤ := fun x a => roundedRead (b a) x
  have hi : ent univ (fun x => (evalBits v x, r x)) = (Fintype.card ι : ℝ) := by
    rw [ent_eq_bitLog_of_injOn (sum_record_injective v b h).injOn, card_univ,
      bool_word_bitLog]
  have hr : ent univ r ≤ ∑ a, ent univ (roundedRead (b a)) := by
    refine LocalPFR.ent_le_sum_of_factors (β := fun _ : A => ℤ)
      (fun a => roundedRead (b a)) univ ?_
    exact fun _ _ _ _ he => funext fun a => he a (mem_univ _)
  rw [← hi]
  exact (ent_pair_le_add _ _ _).trans (add_le_add_right hr _)

end UniformCount.Dense
