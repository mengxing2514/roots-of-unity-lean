module

public import UnityRelations.LeafEnergyDefs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Selecting a neighbourhood with few bad pairs

Bad pairs have few common neighbours. Averaging over one vertex
produces a neighbourhood in which at least half of the vertices
have few bad partners.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset
open scoped Classical

variable {α : Type*} [Fintype α] (N : α → Finset α)

def common (i j : α) : ℝ := ((N i ∩ N j).card : ℝ)

def bad (t : ℝ) (s : Finset α) (i : α) : Finset α :=
  s.filter fun j => common N i j < t

def debt (t : ℝ) (s : Finset α) : ℝ :=
  ∑ i ∈ s, ((bad N t s i).card : ℝ)

theorem debt_eq (t : ℝ) (s : Finset α) :
    debt N t s = ∑ i, ∑ j, if i ∈ s ∧ j ∈ s ∧ common N i j < t then (1 : ℝ) else 0 := by
  have h : ∀ i, (bad N t s i : Finset α) =
      univ.filter fun j => j ∈ s ∧ common N i j < t := fun i => by ext; simp [bad]
  rw [debt]
  have hs : s = univ.filter (fun i => i ∈ s) := by ext; simp
  conv_lhs => arg 1; rw [hs]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp [hi, h, -sum_boole, card_filter]
  · simp [hi]

theorem debt_sum (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ w, debt N t (N w) ≤ (Fintype.card α : ℝ)^2 * t := by
  simp_rw [debt_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : α, ∑ _j : α, t := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      by_cases h : common N i j < t
      · have hh : N i ∩ N j = univ.filter (fun w => i ∈ N w ∧ j ∈ N w) := by
          ext w
          simp only [mem_inter, mem_filter, mem_univ, true_and, hsym i w, hsym j w]
        have he : common N i j = ∑ w, if i ∈ N w ∧ j ∈ N w then (1 : ℝ) else 0 := by
          simp [common, hh, -sum_boole, card_filter]
        simp only [h, and_true, ← he]
        exact h.le
      · simp [h, ht]
    _ = _ := by simp [sq, mul_assoc]

theorem select_neighbourhood [Nonempty α]
    (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i) {k : ℝ} (hk : 16 ≤ k)
    (hd : (Fintype.card α : ℝ)^2 / k ≤ ∑ i, ((N i).card : ℝ)) :
    ∃ s : Finset α, (Fintype.card α : ℝ) / (2*k) ≤ s.card ∧
      8 * debt N ((Fintype.card α : ℝ) / k^4) s ≤ (s.card : ℝ)^2 := by
  let n : ℝ := Fintype.card α
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk0 : 0 < k := by linarith
  let t := n / k^4
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : n * (n/k)^2 ≤ ∑ i, ((N i).card : ℝ)^2 := by
    have hcs : (∑ i, ((N i).card : ℝ))^2 ≤ n * ∑ i, ((N i).card : ℝ)^2 := by
      simpa [n] using sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1 : ℝ))
        (fun i => ((N i).card : ℝ))
    apply le_of_mul_le_mul_left _ hn
    rw [show n * (n * (n/k)^2) = (n^2/k)^2 by ring]
    exact (pow_le_pow_left₀ (by positivity) hd 2).trans hcs
  have he : 8 * (n^2 * t) ≤ n * (n/k)^2 / 2 := by
    dsimp [t]
    field_simp
    nlinarith
  have hav : ∑ i, ((n/(2*k))^2 + 8 * debt N t (N i)) ≤ ∑ i, ((N i).card : ℝ)^2 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum]
    change n * _ + _ ≤ _
    have hb : ∑ i, debt N t (N i) ≤ n^2*t := debt_sum N hsym ht
    have heq : n * (n/(2*k))^2 = n * (n/k)^2 / 4 := by field_simp; ring
    rw [heq]
    linarith [show 0 ≤ n * (n/k)^2 by positivity]
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty hav
  have he0 : 0 ≤ debt N t (N i) := by unfold debt; positivity
  refine ⟨N i, ?_, ?_⟩
  · change n / (2*k) ≤ _
    nlinarith [show (0 : ℝ) ≤ (N i).card by positivity]
  · change 8 * debt N t (N i) ≤ _
    linarith [sq_nonneg (n / (2*k))]

def good (t : ℝ) (i : α) : Finset α := univ.filter fun j => t ≤ common N i j

theorem dense_pairs [Nonempty α]
    (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i) {k : ℝ} (hk : 16 ≤ k)
    (hd : (Fintype.card α : ℝ)^2 / k ≤ ∑ i, ((N i).card : ℝ)) :
    ∃ s : Finset α, (Fintype.card α : ℝ) / k^2 ≤ s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, (Fintype.card α : ℝ) / k^2 ≤
        common (good N ((Fintype.card α : ℝ) / k^4)) i j := by
  obtain ⟨s, hsize, hdebt⟩ := select_neighbourhood N hsym hk hd
  let n : ℝ := Fintype.card α
  let t := n / k^4
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk0 : 0 < k := by linarith
  have hs : 0 < (s.card : ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hhalf : n / k^2 ≤ (s.card : ℝ) / 2 := by
    calc
      _ ≤ n / (2*k) / 2 := by
        field_simp
        nlinarith
      _ ≤ _ := by gcongr
  let A := s.filter fun i => ((bad N t s i).card : ℝ) ≤ (s.card : ℝ) / 4
  have hA : (s.card : ℝ) / 2 ≤ A.card := by
    have hh : ((s \ A).card : ℝ) * (s.card / 4 : ℝ) ≤ debt N t s := by
      calc
        _ = ∑ _i ∈ s \ A, (s.card / 4 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ s \ A, ((bad N t s i).card : ℝ) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨his, hin⟩ := mem_sdiff.mp hi
          exact (not_le.mp (fun h => hin (mem_filter.mpr ⟨his, h⟩))).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
    have hcard : ((s \ A).card : ℝ) + A.card = s.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
    change 8 * debt N t s ≤ _ at hdebt
    apply le_of_mul_le_mul_right _ hs
    nlinarith [congrArg (fun z : ℝ => z * s.card) hcard]
  refine ⟨A, hhalf.trans hA, ?_⟩
  intro i hi j hj
  apply hhalf.trans
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hsub : s ⊆ (good N t i ∩ good N t j) ∪ (bad N t s i ∪ bad N t s j) := by
    intro w hw
    simp only [mem_union, mem_inter, good, bad, mem_filter, mem_univ, hw, true_and]
    by_cases h : t ≤ common N i w
    · by_cases h' : t ≤ common N j w
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr (not_le.mp h'))
    · exact Or.inr (Or.inl (not_le.mp h))
  have hb : (s.card : ℝ) ≤ common (good N t) i j +
      (((bad N t s i).card : ℝ) + (bad N t s j).card) := by
    unfold common
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  change (s.card : ℝ) / 2 ≤ common (good N t) i j
  linarith

end Unity.LeafEnergy
end
