module

public import UnityRelations.LeafEnergyPairs
public import UnityRelations.LeafEnergyGraph
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting differences by common neighbours

Repeated values of intermediate vertices are handled by the collision
count of the original sample. This allows the argument to stay on the
original torsion free group.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset
open scoped Classical Pointwise

variable {α V : Type*} [Fintype α] [AddCommGroup V]
    {x : α → V} {N : α → Finset α} {T D : Finset V} {t k : ℝ}

def reps (T : Finset V) (d : V) : Finset (V × V) :=
  (T ×ˢ T).filter fun p => p.1 - p.2 = d

theorem reps_bound {φ : V → V} (hφ : Function.Injective φ)
    (hN : ∀ i w, w ∈ N i → x i + φ (x w) ∈ T) (i j : α) :
    (common N i j)^2 ≤ ((reps T (x i - x j)).card : ℝ) * pairs x := by
  let f : V → V × V := fun y => (x i + φ y, x j + φ y)
  have hs : ((N i ∩ N j).image x).card ≤ (reps T (x i - x j)).card := by
    apply card_le_card_of_injOn f
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      obtain ⟨hi, hj⟩ := mem_inter.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hN _ _ hi, hN _ _ hj⟩, add_sub_add_right_eq_sub ..⟩
    · intro y _ z _ h
      exact hφ (add_left_cancel (congrArg Prod.fst h))
  exact (image_bound x (N i ∩ N j)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))

theorem differences {φ : V → V} (hφ : Function.Injective φ)
    (hN : ∀ i w, w ∈ N i → x i + φ (x w) ∈ T) (ht : 0 ≤ t)
    (hD : ∀ d ∈ D, ∃ i j, x i - x j = d ∧ t ≤ common N i j) :
    (D.card : ℝ) * t^2 ≤ (T.card : ℝ)^2 * pairs x := by
  have hsum : ∑ d ∈ D, ((reps T d).card : ℝ) ≤ (T.card : ℝ)^2 := by
    rw [← Nat.cast_sum]
    have h := sum_card_fiberwise_eq_card_filter (T ×ˢ T) D (fun p => p.1 - p.2)
    unfold reps
    apply le_trans (Nat.cast_le.mpr (h.le.trans (card_filter_le _ _)))
    rw [card_product, Nat.cast_mul, sq]
  calc
    _ = ∑ _d ∈ D, t^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, ((reps T d).card : ℝ) * pairs x := by
      apply sum_le_sum
      intro d hd
      obtain ⟨i, j, rfl, hij⟩ := hD d hd
      exact (pow_le_pow_left₀ ht hij 2).trans (reps_bound hφ hN i j)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hsum (by positivity)

theorem differences_pow [Nonempty α] {φ : V → V} (hφ : Function.Injective φ)
    (hN : ∀ i w, w ∈ N i → x i + φ (x w) ∈ T) (hk : 0 < k)
    {a b : ℕ} (hT : (T.card : ℝ) ≤ k^b * (Fintype.card α : ℝ)^2 / pairs x)
    (hD : ∀ d ∈ D, ∃ i j, x i - x j = d ∧ (Fintype.card α : ℝ) / k^a ≤ common N i j) :
    (D.card : ℝ) ≤ k^(2*b + 2*a) * (Fintype.card α : ℝ)^2 / pairs x := by
  have he := pairs_pos x
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ (show 0 < ((Fintype.card α : ℝ) / k^a)^2 by positivity)
  apply (differences hφ hN (by positivity) hD).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hT 2) he.le).trans
  rw [pow_add, mul_comm 2 b, mul_comm 2 a, pow_mul, pow_mul]
  exact le_of_eq (by field_simp)

def delta (x : α → V) (N : α → Finset α) (t : ℝ) : Finset V :=
  (univ.filter (fun p : α × α => t ≤ common N p.1 p.2)).image
    (fun p => x p.1 - x p.2)

theorem twice [Nonempty α] (hk : 0 < k)
    (hN : ∀ i w, w ∈ N i → x i + x w ∈ T)
    (hT : (T.card : ℝ) ≤ k * (Fintype.card α : ℝ)^2 / pairs x)
    {A : Finset α} (hA : ∀ i ∈ A, ∀ j ∈ A, (Fintype.card α : ℝ) / k^2 ≤
        common (good N ((Fintype.card α : ℝ) / k^4)) i j) :
    ((A.image x - A.image x).card : ℝ) ≤ k^24 * (Fintype.card α : ℝ)^2 / pairs x := by
  let t := (Fintype.card α : ℝ) / k^4
  have hD : ((delta x N t).card : ℝ) ≤ k^10 * (Fintype.card α : ℝ)^2 / pairs x := by
    apply differences_pow (φ := id) Function.injective_id hN hk (a := 4) (b := 1)
    · simpa using hT
    · intro d hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      exact ⟨p.1, p.2, rfl, (mem_filter.mp hp).2⟩
  have hs : ∀ i w, w ∈ good N t i → x i + -x w ∈ delta x N t := by
    intro i w hw
    exact mem_image.mpr ⟨(i,w), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩,
      sub_eq_add_neg _ _⟩
  apply differences_pow (φ := Neg.neg) neg_injective hs hk (a := 2) (b := 10) hD
  intro d hd
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.mp hd
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
  exact ⟨i, j, rfl, hA i hi j hj⟩

end Unity.LeafEnergy
end
