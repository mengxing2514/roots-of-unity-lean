module

public import UnityRelations.LeafEnergyBSG
public import UnityRelations.LeafEnergyRational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finding a large sample mass in a rational affine space. -/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset Module Submodule Real
open scoped Classical Pointwise

variable {α V : Type*} [Fintype α] [Nonempty α] [AddCommGroup V] [Module ℚ V]

omit [Module ℚ V] [AddCommGroup V] in
private theorem retained_size (x : α → V) {B Y : Finset V} {k : ℝ} (hk : 0 < k)
    (hb : (Fintype.card α : ℝ)^2 ≤ k^6 * B.card * pairs x)
    (hy : (k^30 : ℝ) ^ (-17 : ℝ) * B.card ≤ (Y.card : ℝ))
    (hf : ∀ y ∈ Y, (pairs x : ℝ) / (k^27 * Fintype.card α) ≤ hits x y) :
    (Fintype.card α : ℝ) ≤ k^543 * ∑ y ∈ Y, hits x y := by
  let n : ℝ := Fintype.card α
  let e : ℝ := pairs x
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have he : 0 < e := pairs_pos x
  have hcount : (B.card : ℝ) ≤ k^510 * Y.card := by
    rw [rpow_neg (by positivity), show (17 : ℝ) = ↑(17 : ℕ) by norm_num,
      rpow_natCast, ← pow_mul, inv_mul_le_iff₀ (by positivity)] at hy
    exact hy
  have hmass : (Y.card : ℝ) * (e / (k^27 * n)) ≤ ∑ y ∈ Y, hits x y := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hf
  have hsq : n^2 ≤ k^6 * (k^510 * Y.card) * e :=
    hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by positivity)) he.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ k^543))
  change n ≤ _
  field_simp
  convert hsq using 1; ring

theorem piece (x : α → V) {k : ℝ} (hk : 16 ≤ k)
    (hc : 16 * (Fintype.card α : ℝ)^2 * pairs x ≤ k * pairs (two x)) :
    ∃ (c : V) (W : Submodule ℚ V), Module.Finite ℚ W ∧
      (finrank ℚ W : ℝ) ≤ (40 / log 2) * log (k^30) ∧
      (Fintype.card α : ℝ) ≤ k^543 * ((univ.filter (fun i => x i - c ∈ W)).card : ℝ) := by
  obtain ⟨B, hne, hd, hb, hf⟩ := popular_subset x hk hc
  obtain ⟨Y, hy, hcount, hrank⟩ := rational_piece B hne hd
  have hk0 : 0 < k := by linarith
  have hm := retained_size x hk0 hb hcount (fun y h => hf y (hy h))
  have hyne : Y.Nonempty := by
    by_contra! h
    rw [h, sum_empty, mul_zero] at hm
    exact (not_lt.mpr hm) (by positivity)
  obtain ⟨c, hcy⟩ := hyne
  let W := span ℚ ((Y - Y : Finset V) : Set V)
  refine ⟨c, W, by unfold W; infer_instance, hrank, hm.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_hits, Nat.cast_le]
  apply card_le_card
  intro i hi
  obtain ⟨hi₀, hiy⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi₀, subset_span (mem_sub.mpr ⟨x i, hiy, c, hcy, rfl⟩)⟩

end Unity.LeafEnergy
end
