module

public import UnityRelations.LeafEnergyDifferences
public import UnityRelations.LeafEnergyPopular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A popular subset with small difference set

The two common-neighbour estimates first control a difference set on
the sample indices. Discarding values with tiny multiplicity ensures
that the subsequent dimension theorem retains enough sample mass.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset
open scoped Classical Pointwise

variable {α V : Type*} [Fintype α] [Nonempty α] [AddCommGroup V]
    (x : α → V) {k : ℝ}

theorem small_difference (hk : 16 ≤ k)
    (hc : 16 * (Fintype.card α : ℝ)^2 * pairs x ≤ k * pairs (two x)) :
    ∃ A : Finset V, (Fintype.card α : ℝ) / k^2 ≤ ∑ y ∈ A, hits x y ∧
      ((A - A).card : ℝ) ≤ k^24 * (Fintype.card α : ℝ)^2 / pairs x := by
  obtain ⟨T, ht, hd⟩ := popular x hk hc
  obtain ⟨s, hs, hpair⟩ := dense_pairs (neighbours x T) (neighbours_symm x T) hk hd
  refine ⟨s.image x, hs.trans ?_, twice (by linarith) ?_ ht hpair⟩
  · rw [sum_hits, Nat.cast_le]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ hi⟩
  · exact fun _ _ h => (mem_filter.mp h).2

private theorem retain_mass {n e : ℝ} (hn : 0 < n) (he : 0 < e) (hk : 16 ≤ k) :
    k^24 * n^2 / e * (e / (k^27*n)) + n / k^3 ≤ n / k^2 := by
  have hk0 : 0 < k := by linarith
  field_simp
  linarith

theorem popular_subset (hk : 16 ≤ k)
    (hc : 16 * (Fintype.card α : ℝ)^2 * pairs x ≤ k * pairs (two x)) :
    ∃ B : Finset V, B.Nonempty ∧
      ((B - B).card : ℝ) ≤ k^30 * B.card ∧
      (Fintype.card α : ℝ)^2 ≤ k^6 * B.card * pairs x ∧
      ∀ y ∈ B, (pairs x : ℝ) / (k^27 * Fintype.card α) ≤ hits x y := by
  obtain ⟨A, hm, hd⟩ := small_difference x hk hc
  let n : ℝ := Fintype.card α
  let e := (pairs x : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have he : 0 < e := pairs_pos x
  have hk0 : 0 < k := by linarith
  have hne : A.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hm
    exact (not_lt.mpr hm) (by positivity)
  have ha : (A.card : ℝ) ≤ k^24 * n^2 / e :=
    (Nat.cast_le.mpr (card_le_card_sub_right hne)).trans hd
  let u := e / (k^27 * n)
  have hu : 0 < u := by unfold u; positivity
  let B := A.filter fun y => u ≤ hits x y
  have hsub : B ⊆ A := filter_subset _ _
  have hrem : ∑ y ∈ A \ B, hits x y ≤ k^24 * n^2 / e * u := by
    calc
      _ ≤ ∑ _y ∈ A \ B, u := by
        apply sum_le_sum
        intro y hy
        obtain ⟨hyA, hyB⟩ := mem_sdiff.mp hy
        exact le_of_not_ge fun h => hyB (mem_filter.mpr ⟨hyA, h⟩)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ha) hu.le
  have hmB : n / k^3 ≤ ∑ y ∈ B, hits x y := by
    rw [← sum_sdiff hsub] at hm
    change n / k^2 ≤ _ at hm
    have hs : k^24 * n^2 / e * u + n / k^3 ≤ n / k^2 := retain_mass hn he hk
    linarith
  have hm2 : n^2 ≤ k^6 * B.card * e := by
    have hb := (pow_le_pow_left₀ (by positivity) hmB 2).trans
      ((cs_card _ _).trans (mul_le_mul_of_nonneg_left (sum_hits_sq_le x B) (by positivity)))
    rw [div_pow, ← pow_mul, div_le_iff₀ (by positivity)] at hb
    change n^2 ≤ ((B.card : ℝ) * e) * k^6 at hb
    exact hb.trans_eq (by ring)
  have hB : B.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hmB
    exact (not_lt.mpr hmB) (by positivity)
  refine ⟨B, hB, ?_, hm2, fun _ h => (mem_filter.mp h).2⟩
  have hs : B - B ⊆ A - A := by
    intro y hy
    obtain ⟨a, ha', b, hb', rfl⟩ := mem_sub.mp hy
    exact mem_sub.mpr ⟨a, hsub ha', b, hsub hb', rfl⟩
  apply ((Nat.cast_le.mpr (card_le_card hs)).trans hd).trans
  apply (div_le_iff₀ he).mpr
  apply (mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ k^24)).trans
  exact le_of_eq (by ring)

end Unity.LeafEnergy
end
