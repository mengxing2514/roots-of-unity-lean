module

public import UnityRelations.ProgressionVarianceGood
public import UnityRelations.RowSamplingLocal

/-!
# Averaging the local interpolation bound

The good pairs comprise at least a quarter of the square. At most a tenth
of the entire cube can have an excessive rank deficit for any fixed row.
This leaves a positive proportion of triples at which the row has a
certificate. Interchanging the two finite sums counts all ordered rows.
-/

@[expose] public section
noncomputable section
namespace Unity.RowSampling
open Finset Module Unity.ProgressionVariance
open scoped Classical

variable {m u : ℕ} [NeZero m] {α : Type*} [Fintype α]

abbrev Triple (m : ℕ) := (ZMod m × ZMod m) × ZMod m

def triples (m : ℕ) [NeZero m] : Finset (Triple m) :=
  (univ.filter fun p : ZMod m × ZMod m => Good p.1 p.2) ×ˢ univ

theorem triples_card (m : ℕ) [NeZero m] :
    (m : ℝ)^3 ≤ 4 * (triples m).card ∧ ((triples m).card : ℝ) ≤ (m : ℝ)^3 := by
  constructor
  · have hh := Nat.mul_le_mul_right m (good_card m)
    simp only [triples, card_product, card_univ, ZMod.card]
    rw [← Nat.pow_succ, mul_assoc] at hh
    exact_mod_cast hh
  · have hh := card_le_univ (triples m)
    simp only [Triple, Fintype.card_prod, ZMod.card] at hh
    rw [pow_succ, sq]
    exact_mod_cast hh

theorem sum_triples (d : ZMod m → ZMod m → ZMod m → ℕ) :
    (∑ t ∈ triples m, (d t.2 t.1.1 t.1.2 : ℝ)) =
      ∑ B, ∑ C, ∑ A, if Good B C then (d A B C : ℝ) else 0 := by
  rw [triples, sum_product, sum_filter, Fintype.sum_prod_type]
  simp only [sum_ite_irrel, sum_const_zero]

theorem certified_many (z : α → Fin u → ℂ) (x : α) {K : ℕ} (hK : 0 < K)
    (d : ZMod m → ZMod m → ZMod m → ℕ)
    (h : (∑ B, ∑ C, ∑ A, if Good B C then (d A B C : ℝ) else 0) ≤
      (m : ℝ)^3 * K / 10)
    (hl : ∀ A B C, d A B C < K → Certified z (20*K) x B C) :
    (m : ℝ)^3 ≤ 8 * ∑ t ∈ triples m, if Certified z (20*K) x t.1.1 t.1.2 then (1:ℝ) else 0 := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have aux (t : Triple m) :
      (K : ℝ) ≤ K * (if Certified z (20*K) x t.1.1 t.1.2 then (1:ℝ) else 0) +
        d t.2 t.1.1 t.1.2 := by
    by_cases hc : Certified z (20*K) x t.1.1 t.1.2
    · rw [ite_eq_left hc, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right hc, mul_zero, zero_add]
      exact_mod_cast le_of_not_gt (fun he => hc (hl _ _ _ he))
  have ha := Finset.sum_le_sum (s := triples m) (fun t _ => aux t)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_triples] at ha
  apply le_of_mul_le_mul_left _ hk
  linarith only [ha, h, mul_le_mul_of_nonneg_right (triples_card m).1 hk.le,
    show 0 ≤ (m : ℝ)^3 * K by positivity]

theorem ordered (W : Submodule ℚ ℂ) [Module.Finite ℚ W]
    (z : α → Fin u → ℂ) (hz : ∀ x, Admissible m W (z x)) (hi : Function.Injective z)
    (hu : 0 < u) (T : ℕ) (hT : 0 < T)
    (hscale : (m : ℝ) / m.totient * (finrank ℚ W + u : ℕ) ≤ (T : ℝ)^2) :
    let K := 20000 * (finrank ℚ W + u) * T
    (Fintype.card α : ℝ) ≤ 8 * ((20*K + 2*u).choose (2*u) : ℝ) := by
  intro K
  have hK : 0 < K := by unfold K; positivity
  let I (x : α) (t : Triple m) := if Certified z (20*K) x t.1.1 t.1.2 then (1:ℝ) else 0
  have hleft (x : α) : (m : ℝ)^3 ≤ 8 * ∑ t ∈ triples m, I x t := by
    obtain ⟨d, hd, hl⟩ := at_point W z hz hu T K hT hscale x
    refine certified_many z x hK d (hd.trans_eq ?_) hl
    unfold K
    push_cast
    ring
  have hright (t : Triple m) (ht : t ∈ triples m) :
      ∑ x, I x t ≤ ((20*K + 2*u).choose (2*u) : ℝ) := by
    have hg := (mem_filter.mp (mem_product.mp ht).1).2
    simp only [I, sum_boole]
    exact_mod_cast certified_card z (fun x => (hz x).1) hi (20*K) _ _ hg _
      (fun _ hx => (mem_filter.mp hx).2)
  have hl := sum_le_sum (s := univ) (fun x _ => hleft x)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm] at hl
  have hr := sum_le_sum hright
  rw [sum_const, nsmul_eq_mul] at hr
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  apply le_of_mul_le_mul_right _ (pow_pos hm 3)
  exact hl.trans ((mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right
    (triples_card m).2 (Nat.cast_nonneg _))) (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

end Unity.RowSampling
