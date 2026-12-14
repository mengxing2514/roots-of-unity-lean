import UniformCount.DenseDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace UniformCount.Dense

open scoped Classical
open Finset Unity.CyclotomicSlice Real

/-! Reduction of binary sub-sums to nonnegative integer representations
whose positive support is dissociated. -/

variable {ι : Type} [Fintype ι]

def positiveSupport (x : ι → ℕ) : Finset ι := univ.filter fun i => 0 < x i

def evalNat (v : ι → ℂ) (x : ι → ℕ) : ℂ := ∑ i, (x i : ℂ) * v i

private lemma eval_add_set (v : ι → ℂ) (x : ι → ℕ) (a : Finset ι) (d : ℕ) :
    (∑ i, ((x i + (if i ∈ a then d else 0) : ℕ) : ℂ) * v i) =
      evalNat v x + (d : ℂ) * ∑ i ∈ a, v i := by
  calc
    _ = ∑ i, ((x i : ℂ) * v i + if i ∈ a then (d : ℂ) * v i else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ a <;> simp [hi, add_mul]
    _ = _ := by rw [sum_add_distrib, sum_ite_mem, univ_inter, mul_sum, evalNat]

private lemma total_add_set (x : ι → ℕ) (a : Finset ι) (d : ℕ) :
    (∑ i, (x i + if i ∈ a then d else 0)) = (∑ i, x i) + a.card * d := by
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Subtract on a and add on b. Choose the smallest coefficient on a \\ b,
so a positive coordinate disappears and no new one is introduced. -/
private lemma reduce_support (v : ι → ℂ) (x : ι → ℕ) {a b : Finset ι}
    (ha : a ⊆ positiveSupport x) (hb : b ⊆ positiveSupport x)
    (hc : b.card ≤ a.card) (hne : a ≠ b) (he : ∑ i ∈ a, v i = ∑ i ∈ b, v i) :
    ∃ y : ι → ℕ, evalNat v y = evalNat v x ∧ (∑ i, y i) ≤ ∑ i, x i ∧
      (positiveSupport y).card < (positiveSupport x).card := by
  have hdiff : (a \ b).Nonempty :=
    sdiff_nonempty.mpr fun h => hne (eq_of_subset_of_card_le h hc)
  obtain ⟨r, hr, hmin⟩ := exists_min_image (a \ b) x hdiff
  obtain ⟨hra, hrb⟩ := mem_sdiff.mp hr
  let y := fun i => x i + (if i ∈ b then x r else 0) - (if i ∈ a then x r else 0)
  have hbalance (i : ι) :
      y i + (if i ∈ a then x r else 0) = x i + (if i ∈ b then x r else 0) := by
    apply Nat.sub_add_cancel
    by_cases hia : i ∈ a
    · by_cases hib : i ∈ b
      · simp [hia, hib]
      · simpa [hia, hib] using hmin i (mem_sdiff.mpr ⟨hia, hib⟩)
    · simp [hia]
  refine ⟨y, ?_, ?_, ?_⟩
  · have hval : evalNat v y + (x r : ℂ) * ∑ i ∈ a, v i =
        evalNat v x + (x r : ℂ) * ∑ i ∈ b, v i := by
      rw [← eval_add_set, ← eval_add_set]
      apply sum_congr rfl
      intro i _
      rw [hbalance]
    rw [he] at hval
    exact add_right_cancel hval
  · have hw : (∑ i, y i) + a.card * x r = (∑ i, x i) + b.card * x r := by
      rw [← total_add_set, ← total_add_set]
      exact sum_congr rfl fun i _ => hbalance i
    have hle := Nat.mul_le_mul_right (x r) hc
    omega
  · have hsub : positiveSupport y ⊆ positiveSupport x := by
      intro i hi
      by_cases hib : i ∈ b
      · exact hb hib
      · have hy : 0 < y i := (mem_filter.mp hi).2
        have hx := hbalance i
        rw [ite_eq_right hib] at hx
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    apply card_lt_card
    refine (ssubset_iff_of_subset hsub).mpr ⟨r, ha hra, ?_⟩
    simp [positiveSupport, y, hra, hrb]

/-- Every binary sum can be represented with at most n total units on an
independent support. This includes the empty domain and the zero vector. -/
theorem independent_representation (v : ι → ℂ) (bits : ι → Bool) :
    ∃ x : ι → ℕ, evalNat v x = evalBits v bits ∧ (∑ i, x i) ≤ Fintype.card ι ∧
      IndependentSums (positiveSupport x) v := by
  let good (n : ℕ) := ∃ x : ι → ℕ, evalNat v x = evalBits v bits ∧
    (∑ i, x i) ≤ Fintype.card ι ∧ (positiveSupport x).card = n
  have hex : ∃ n, good n := by
    let u := fun i => if bits i then (1 : ℕ) else 0
    refine ⟨(positiveSupport u).card, u, ?_, ?_, rfl⟩
    · unfold evalNat evalBits
      apply sum_congr rfl
      intro i _
      cases h : bits i <;> simp [u, h]
    · simpa using sum_le_card_nsmul univ u 1
        (fun i _ => by unfold u; split <;> omega)
  obtain ⟨x, hxv, hxt, hxs⟩ := Nat.find_spec hex
  refine ⟨x, hxv, hxt, ?_⟩
  intro a b ha hb he
  by_contra hne
  have hred : ∃ y : ι → ℕ, evalNat v y = evalNat v x ∧ (∑ i, y i) ≤ ∑ i, x i ∧
      (positiveSupport y).card < (positiveSupport x).card := by
    rcases le_total b.card a.card with hc | hc
    · exact reduce_support v x ha hb hc hne he
    · exact reduce_support v x hb ha hc (Ne.symm hne) he.symm
  obtain ⟨y, hyv, hyt, hys⟩ := hred
  have hmin := Nat.find_min' hex
    (show good (positiveSupport y).card from ⟨y, hyv.trans hxv, hyt.trans hxt, rfl⟩)
  omega

end UniformCount.Dense
