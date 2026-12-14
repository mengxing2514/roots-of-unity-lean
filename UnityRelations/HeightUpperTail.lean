module

public import UnityRelations.HeightUpperGuard

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Rough

open Finset
open scoped Classical

open Unity.MomentInsertion Unity.MergedAxes Unity.MomentInduction Unity.EntropyGain
open Unity.PrimeProducts

/-! A rough starting list has uniformly tiny total potential. We
only need the elementary bound counting all integers in each interval. -/

variable {β C : ℝ}

theorem tail_const (hb : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ 2 + 2 * (2 : ℝ) ^ (-β) * C ≤ C := by
  have h : (2 : ℝ) ^ (-β) < 2⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hp : 0 < 1 - 2 * (2 : ℝ) ^ (-β) := by linarith
  refine ⟨2 / (1 - 2 * (2 : ℝ) ^ (-β)), by positivity, ?_⟩
  have he := div_mul_cancel₀ (2 : ℝ) hp.ne'
  linarith only [he]

theorem tail_weight (hb : 1 < β) (hc : 0 < C)
    (hc' : 2 + 2 * (2 : ℝ) ^ (-β) * C ≤ C)
    (s : Finset ℕ) (x : ℕ) (hx : 1 ≤ x) (hs : ∀ p ∈ s, x ≤ p) :
    ∑ p ∈ s, weight β p ≤ C * x * weight β x := by
  suffices ∀ n x : ℕ, 1 ≤ x → ∀ t ⊆ s, (∀ p ∈ t, x ≤ p ∧ p < x+n) →
      ∑ p ∈ t, weight β p ≤ C * x * weight β x by
    exact this (s.sup id + 1) x hx s (Subset.refl _) (fun p hp =>
      ⟨hs p hp, by have h : p ≤ s.sup id := le_sup (f := id) hp; omega⟩)
  intro n
  induction n with
  | zero =>
    intro y hy t _ ht
    have he : t = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by have := ht p hp; omega)
    rw [he, sum_empty]
    exact mul_nonneg (by positivity) (weight_nonneg ..)
  | succ n ih =>
    intro y hy t hsub ht
    let A := t.filter (fun p => p < 2*y)
    let B := t.filter (fun p => ¬ p < 2*y)
    have hB := ih (2*y) (by omega) B ((filter_subset _ _).trans hsub)
      (fun p hp => by
        obtain ⟨ht', hn⟩ := mem_filter.mp hp
        have := ht p ht'
        omega)
    have hA : ∑ p ∈ A, weight β p ≤ (↑(2*y) : ℝ) * weight β y := by
      have hcard : A.card ≤ 2*y := by
        simpa only [card_range] using card_le_card (show A ⊆ range (2*y) from
          fun p hp => mem_range.mpr (mem_filter.mp hp).2)
      refine le_trans (sum_le_sum (g := fun _ => weight β y)
        (fun p hp => weight_decreasing (by linarith) hy (ht p (mem_filter.mp hp).1).1)) ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (weight_nonneg ..)
    have hAB := add_le_add hA hB
    rw [show (∑ p ∈ A, weight β p) + ∑ p ∈ B, weight β p = ∑ p ∈ t, weight β p from
      sum_filter_add_sum_filter_not _ _ _, weight_twice, Nat.cast_mul, Nat.cast_ofNat] at hAB
    linarith only [hAB, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg y)) (weight_nonneg β y)]

private theorem scale_power (hb : 1 < β) (C : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ u : ℕ, 2 ≤ u →
      C * ((u ^ d : ℕ) : ℝ) * weight β (u ^ d) < weight β u := by
  obtain ⟨b, hcb⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  obtain ⟨d, hd⟩ := exists_nat_gt ((β + b)/(β - 1))
  have he := (div_lt_iff₀ (by linarith : 0 < β - 1)).mp hd
  have hd1 : 1 ≤ d := by
    by_contra! h
    have : d = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at he
    linarith only [he, hb, (Nat.cast_nonneg b : (0 : ℝ) ≤ _)]
  refine ⟨d, hd1, ?_⟩
  intro u hu
  have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hu' : (0 : ℝ) < u := by linarith
  have hcu : C < (u : ℝ)^b := hcb.trans_le (pow_le_pow_left₀ (by norm_num) hu2 b)
  unfold MomentInsertion.weight
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul hu'.le, mul_assoc]
  have hpu : 0 < (u : ℝ)^d * (u : ℝ) ^ ((d : ℝ) * -β) := by positivity
  refine (mul_lt_mul_of_pos_right hcu hpu).trans_le ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (u : ℝ) d,
    ← Real.rpow_add hu', ← Real.rpow_add hu']
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [he])

/-- A fixed power of the reserved range suffices for all starting lists. -/
theorem exists_guard_power :
    ∃ β : ℝ, ∃ d : ℕ, ∃ hβ : 1 < β, ∃ hs : (fraction theta) ^ (-β) ≤ 2,
      1 ≤ d ∧ ∀ z : ℕ, ∀ hz : cutoff theta 65536 < z, ∀ B : List ℕ, B.Nodup →
      (∀ p ∈ B, p.Prime ∧ (2*z) ^ d ≤ p) → (Guard.mk z β hz hβ hs).Holds B := by
  obtain ⟨β, hβ, hs⟩ := choose_exponent (half_lt_fraction theta_pos)
    (fraction_lt_one theta_le_one)
  obtain ⟨C, hc, hc'⟩ := tail_const hβ
  obtain ⟨d, hd, hpow⟩ := scale_power hβ C
  refine ⟨β, d, hβ, hs.le, hd, ?_⟩
  intro z hz B hnd hp
  have hz1 : 1 ≤ z := by omega
  have hz2 : 2 ≤ 2*z := by omega
  have hzlt : z < (2*z) ^ d := by
    exact lt_of_lt_of_le (by omega : z < 2*z) (Nat.le_self_pow (by omega) _)
  apply Guard.Holds.of_primes hnd (fun i hi => ⟨(hp i hi).1, hzlt.trans_le (hp i hi).2⟩)
  change mass β 1 B < weight β (2*z)
  have hw (p : ℕ) (h : p ∈ B) : 1 ≤ p := (hp p h).1.pos
  have he : B.map (fun p => if 1 ≤ p then weight β p else 0) = B.map (weight β) :=
    List.map_congr_left fun p h => ite_eq_left (hw p h)
  rw [mass, he, ← List.sum_toFinset _ hnd]
  exact (tail_weight hβ hc hc' _ _ (by omega : 1 ≤ (2*z)^d)
    (fun p h => (hp p (List.mem_toFinset.mp h)).2)).trans_lt (hpow _ hz2)

end Unity.HeightUpper.Rough
end
