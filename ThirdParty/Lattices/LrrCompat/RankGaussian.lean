module

public import QL.Lattice.ReverseMinkowski.Count
public import QL.Lattice.Euclid.Volume.Covolume
public import QL.Lattice.Gauss.Mass.Coset
public import LrrCompat.GaussianSeries

@[expose] public section

/-! Use the binomial, rather than the relaxed power, in LRR Lemma 4.3.
Integer squared-norm shells and the negative-binomial series then give a
rank-linear exponential estimate without invoking spectral comparison. -/

namespace QL.ReverseMinkowski

open Real Euclid Finset
open scoped BigOperators

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V}

theorem gaussianMass_rank_majorant (h : IsDiscreteLattice L)
    (stable : ∀ W ≤ L, 1 ≤ covolume W) {s : ℝ} (hs : 0 < s) :
    gaussianMass s (L : Set V) ≤
      (1 / (1 - exp (-π / (200 * s ^ 2))) ^ (latticeRank L + 1)) ^ 2 := by
  classical
  let n := latticeRank L
  let q := exp (-π / (200 * s ^ 2))
  have hq₀ : 0 < q := exp_pos _
  have hq₁ : q < 1 := by
    dsimp [q]; apply exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (by positivity)
  refine Real.tsum_le_of_sum_le (fun _ => (gaussianWeight_pos ..).le) (fun (S : Finset L) => ?_)
  let shell (w : L) := ⌊‖(w : V)‖ ^ 2⌋₊
  have long (w : L) (hw : w ≠ 0) : 1 ≤ ‖(w : V)‖ :=
    covol_span_singleton (x := (w : V)) (by simpa using hw) ▸
      stable _ ((Submodule.span_singleton_le_iff_mem ..).mpr w.2)
  let N := S.sup shell
  have hN (w : L) (hw : w ∈ S.erase 0) : shell w ∈ Icc 1 N :=
    mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast one_le_pow₀ (long w (ne_of_mem_erase hw))),
      le_sup (mem_of_mem_erase hw)⟩
  have hb (j : ℕ) (hj : j ∈ Icc 1 N) :
      (∑ w ∈ S.erase 0 with shell w = j, gaussianWeight s (w : V)) ≤
        2 * ((n + 200 * j).choose n : ℕ) * q ^ (200 * j) := by
    let T := (S.erase 0).filter (fun w => shell w = j)
    have hj₀ := (mem_Icc.mp hj).1
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj₀
    have hR : 1 ≤ sqrt ((j : ℝ) + 1) := (Real.le_sqrt' one_pos).mpr (by linarith)
    have hshort (w : L) (hw : w ∈ T) : ‖(w : V)‖ ≤ sqrt ((j : ℝ) + 1) := by
      have hw' := (mem_filter.mp hw).2
      have ht := Nat.lt_floor_add_one (‖(w : V)‖ ^ 2)
      change ⌊‖(w : V)‖ ^ 2⌋₊ = j at hw'
      rw [hw'] at ht
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ht.le
    have hn : T.card ≤ 2 * (n + 200 * j).choose n := by
      have hn₀ := card_le_choose h stable hR T hshort
      have hD : ⌊100 * sqrt ((j : ℝ) + 1) ^ 2⌋₊ = 100 * (j + 1) := by
        rw [sq_sqrt (by positivity), show (100 : ℝ) * ((j : ℝ) + 1) =
          ((100 * (j + 1) : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      rw [hD, ← Nat.choose_symm_add] at hn₀
      exact hn₀.trans (Nat.mul_le_mul_left 2
        (Nat.choose_le_choose n (by omega)))
    have hweight (w : L) (hw : w ∈ T) :
        gaussianWeight s (w : V) ≤ q ^ (200 * j) := by
      have hw' := (mem_filter.mp hw).2
      have hjle : (j : ℝ) ≤ ‖(w : V)‖ ^ 2 := hw' ▸ Nat.floor_le (by positivity)
      have he : q ^ (200 * j) = exp (-π * ((j : ℝ) / s ^ 2)) := by
        unfold q
        rw [← exp_nat_mul]
        push_cast
        congr 1
        field_simp
      rw [he, gaussianWeight, exp_le_exp]
      exact mul_le_mul_of_nonpos_left
        (div_le_div_of_nonneg_right hjle (by positivity)) (by linarith [pi_pos])
    calc
      _ ≤ T.card * q ^ (200 * j) :=
        (sum_le_card_nsmul _ _ _ hweight).trans_eq (nsmul_eq_mul ..)
      _ ≤ _ := by
        have hz : (T.card : ℝ) ≤ 2 * ((n + 200 * j).choose n : ℕ) := by exact_mod_cast hn
        exact mul_le_mul_of_nonneg_right hz (by positivity)
  calc
    ∑ w ∈ S, gaussianWeight s (w : V) ≤
        ∑ w ∈ insert 0 (S.erase 0), gaussianWeight s (w : V) :=
      sum_le_sum_of_subset_of_nonneg (subset_insert_iff.mpr subset_rfl)
        (fun _ _ _ => (gaussianWeight_pos ..).le)
    _ = 1 + ∑ j ∈ Icc 1 N, ∑ w ∈ S.erase 0 with shell w = j, gaussianWeight s (w : V) := by
      rw [sum_insert (notMem_erase 0 S), sum_fiberwise_of_maps_to hN,
        Submodule.coe_zero, gaussianWeight_zero]
    _ ≤ 1 + 2 * (∑ j ∈ Icc 1 N, ((n + 200 * j).choose n : ℕ) * q ^ (200 * j)) := by
      rw [mul_sum]
      apply add_le_add_right _ 1
      apply sum_le_sum
      intro j hj
      simpa only [mul_assoc] using hb j hj
    _ ≤ _ := RoughRankSeries.shell_majorant n 200 N (by norm_num) hq₀.le hq₁

theorem gaussianMass_rank_exp (h : IsDiscreteLattice L)
    (stable : ∀ W ≤ L, 1 ≤ covolume W) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    gaussianMass s (L : Set V) ≤ exp (
      (4 / (1 - exp (-π / 200))) * latticeRank L * exp (-π / (200 * s ^ 2))) := by
  by_cases h0 : L = ⊥
  · subst L
    simp [gaussianMass, Submodule.bot_coe, gaussianWeight_zero]
  · have hq : exp (-π / (200 * s ^ 2)) ≤ exp (-π / 200) := by
      rw [exp_le_exp]
      have hh : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs.le (show 0 ≤ 1 - s by linarith)]
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)
    have hq0 : exp (-π / 200) < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (by positivity))
    exact RoughRankSeries.shell_exp_majorant (h.one_le_rk h0) (exp_pos _).le hq hq0
      (gaussianMass_rank_majorant h stable hs)

end QL.ReverseMinkowski
