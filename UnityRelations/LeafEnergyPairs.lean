module

public import UnityRelations.LeafEnergyDefs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multiplicities and collisions

All counts are on sample indices. An image of a set of indices has
cardinality at least the square of its size divided by the total
number of equal pairs.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset
open scoped Classical

variable {α V : Type*} [Fintype α]

def hits (x : α → V) (z : V) : ℝ := ((univ.filter fun i => x i = z).card : ℝ)

theorem hits_nonneg (x : α → V) (z : V) : 0 ≤ hits x z := by
  unfold hits
  positivity

theorem sum_hits (x : α → V) (T : Finset V) :
    ∑ z ∈ T, hits x z = ((univ.filter fun i => x i ∈ T).card : ℝ) := by
  simp only [hits, ← Nat.cast_sum]
  exact congrArg Nat.cast (sum_card_fiberwise_eq_card_filter univ T x)

theorem sum_hits_le (x : α → V) (T : Finset V) :
    ∑ z ∈ T, hits x z ≤ Fintype.card α := by
  rw [sum_hits, Nat.cast_le]
  exact (card_filter_le _ _).trans_eq card_univ

theorem sum_by_hits (x : α → V) (f : V → ℝ) :
    ∑ z ∈ univ.image x, hits x z * f z = ∑ i, f (x i) := by
  have h : ∀ i ∈ (univ : Finset α), x i ∈ univ.image x :=
    fun i hi => mem_image_of_mem _ hi
  simpa only [hits, sum_const, nsmul_eq_mul] using sum_fiberwise_of_maps_to' h f

theorem pairs_eq_sum (x : α → V) : (pairs x : ℝ) = ∑ i, hits x (x i) := by
  simp only [pairs, hits, card_filter, Fintype.sum_prod_type, Nat.cast_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [eq_comm (a := x i)]

theorem pairs_eq_sum_sq (x : α → V) :
    (pairs x : ℝ) = ∑ z ∈ univ.image x, hits x z ^ 2 := by
  simp only [sq, sum_by_hits, pairs_eq_sum]

theorem pairs_pos [Nonempty α] (x : α → V) : 0 < (pairs x : ℝ) := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨(i,i), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)

theorem sum_hits_sq_le (x : α → V) (T : Finset V) :
    ∑ z ∈ T, hits x z ^ 2 ≤ pairs x := by
  rw [pairs_eq_sum_sq]
  calc
    _ ≤ ∑ z ∈ T ∪ univ.image x, hits x z ^ 2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      symm
      apply sum_subset subset_union_right
      intro z _ hz
      have he : (univ.filter fun i => x i = z) = ∅ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun h => hz (mem_image.mpr ⟨i, mem_univ _, h⟩)
      simp [hits, he]

theorem cs_card {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i^2 := by
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

theorem image_bound (x : α → V) (s : Finset α) :
    (s.card : ℝ)^2 ≤ ((s.image x).card : ℝ) * pairs x := by
  have h : s ⊆ univ.filter fun i => x i ∈ s.image x :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ hi⟩
  have h' : (s.card : ℝ) ≤ ∑ z ∈ s.image x, hits x z := by
    rw [sum_hits, Nat.cast_le]
    exact card_le_card h
  exact (pow_le_pow_left₀ (by positivity) h' 2).trans
    ((cs_card _ _).trans (mul_le_mul_of_nonneg_left (sum_hits_sq_le _ _) (by positivity)))

variable [AddCommGroup V]

def two (x : α → V) (p : α × α) : V := x p.1 + x p.2

theorem hits_two_le (x : α → V) (z : V) : hits (two x) z ≤ pairs x := by
  have h : hits (two x) z = ∑ i, hits x (z - x i) := by
    unfold hits
    rw [card_filter, Fintype.sum_prod_type]
    simp only [card_filter, Nat.cast_sum, two]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [eq_sub_iff_add_eq, add_comm (x j)]
    split <;> simp_all only [ite_true, ite_false]
  rw [h, ← sum_by_hits x (fun y => hits x (z - y))]
  have hi : Set.InjOn (fun y => z - y) (↑(univ.image x) : Set V) :=
    fun _ _ _ _ h => sub_right_injective h
  have hs : ∑ y ∈ univ.image x, hits x (z - y)^2 ≤ pairs x := by
    simpa only [sum_image hi] using
      sum_hits_sq_le x ((univ.image x).image fun y => z - y)
  have hh := sum_le_sum (s := univ.image x) fun y _ =>
    show 2 * (hits x y * hits x (z - y)) ≤ hits x y ^ 2 + hits x (z - y) ^ 2 by
      nlinarith [sq_nonneg (hits x y - hits x (z - y))]
  rw [← mul_sum, sum_add_distrib, ← pairs_eq_sum_sq] at hh
  linarith

end Unity.LeafEnergy
end
