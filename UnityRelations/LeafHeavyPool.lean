module

public import UnityRelations.LeafHeavyDefs
public import UnityRelations.HeightEdgesBasic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite pool of records

Charge each entry of multiplicity k the weight 64⁻ᵏ. Even after
specifying the root and the sum of the signed coefficients, the mass
at a fixed row and multiplicity is at most 2⁻ᵏ. The product over all
allowed entries then counts all subsets at once.
-/

@[expose] public section
noncomputable section

namespace Unity.LeafHeavy
open Finset Real Unity.HeightEdges
open scoped Classical

variable {ι : Type*} [Fintype ι] {d P m k : ℕ}

/-- The signed sum lies between minus k² and k². -/
def bin (ι : Type*) [Fintype ι] (d k : ℕ) : Finset (Entry ι) :=
  (univ ×ˢ (roots d ×ˢ range (2 * k ^ 2 + 1))).image fun a : ι × ℂ × ℕ =>
    ⟨a.1, a.2.1, k, (a.2.2 : ℤ) - ((k ^ 2 : ℕ) : ℤ)⟩

theorem mem_bin (hd : 0 < d) (i : ι) (x : ℂ) (b : ℤ) (hx : x ^ d = 1)
    (hb : b.natAbs ≤ k ^ 2) : (⟨i, x, k, b⟩ : Entry ι) ∈ bin ι d k := by
  let a := k ^ 2
  change b.natAbs ≤ a at hb
  refine mem_image.mpr ⟨(i, x, (b + (a : ℤ)).toNat),
    mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨(mem_roots hd).mpr hx, ?_⟩⟩, ?_⟩
  · exact mem_range.mpr (show (b + (a : ℤ)).toNat < 2 * a + 1 by omega)
  · have he : (((b + (a : ℤ)).toNat : ℕ) : ℤ) - a = b := by omega
    change (⟨i, x, k, (((b + (a : ℤ)).toNat : ℕ) : ℤ) - a⟩ : Entry ι) = ⟨i, x, k, b⟩
    rw [he]

private theorem bin_degree {e : Entry ι} (he : e ∈ bin ι d k) : e.2.2.1 = k := by
  obtain ⟨_, _, rfl⟩ := mem_image.mp he
  rfl

private theorem bin_card (hd : 0 < d) (hp : log (d : ℝ) ≤ log 4 * P)
    (hk : P ^ 2 < k) : (bin ι d k).card ≤ Fintype.card ι * 32 ^ k := by
  have hpk : P ≤ k := le_trans (Nat.le_self_pow (by decide) _ : P ≤ P ^ 2) hk.le
  have hd' : d ≤ 4 ^ k := by
    have ht : log (d : ℝ) ≤ log ((4 : ℝ) ^ k) := by
      rw [Real.log_pow, mul_comm]
      exact hp.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hpk)
        (Real.log_nonneg (by norm_num)))
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp ht
  have hm : 2 * k ^ 2 + 1 ≤ 8 ^ k := by
    calc
      _ ≤ (k + 1) ^ 3 := by nlinarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3)]
      _ ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = _ := by rw [pow_right_comm]; norm_num
  refine Finset.card_image_le.trans ?_
  rw [card_product, card_product, card_univ, roots_card hd, card_range]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul hd' hm).trans_eq ?_)
  rw [← mul_pow]
  rfl

def alphabet (ι : Type*) [Fintype ι] (P d m : ℕ) : Finset (Entry ι) :=
  ((range (m + 1)).filter fun k => P ^ 2 < k).biUnion (bin ι d)

def pool (ι : Type*) [Fintype ι] (P d m : ℕ) : Finset (Finset (Entry ι)) :=
  (alphabet ι P d m).powerset.filter fun S => (∑ e ∈ S, e.2.2.1) ≤ m

private theorem bin_weight (hd : 0 < d) (hp : log (d : ℝ) ≤ log 4 * P)
    (hk : P ^ 2 < k) :
    ∑ e ∈ bin ι d k, (1 / 64 : ℝ) ^ e.2.2.1 ≤
      (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ k := by
  calc
    _ = ∑ _ ∈ bin ι d k, (1 / 64 : ℝ) ^ k := sum_congr rfl fun e he => by rw [bin_degree he]
    _ = ((bin ι d k).card : ℝ) * (1 / 64 : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card ι : ℝ) * 32 ^ k) * (1 / 64 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast bin_card (ι := ι) hd hp hk) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

private theorem alphabet_weight (hd : 0 < d) (hp : log (d : ℝ) ≤ log 4 * P)
    (hι : Fintype.card ι ≤ m) :
    ∑ e ∈ alphabet ι P d m, (1 / 64 : ℝ) ^ e.2.2.1 ≤ (m : ℝ) * 2 := by
  let s := (range (m + 1)).filter fun k => P ^ 2 < k
  have hdis : (s : Set ℕ).PairwiseDisjoint (bin ι d) := by
    intro k _ l _ hkl
    exact Finset.disjoint_left.mpr fun e he he' =>
      hkl ((bin_degree he).symm.trans (bin_degree he'))
  have hgeo : (∑ k ∈ range (m + 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
      div_le_iff_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1)]
  rw [alphabet, Finset.sum_biUnion hdis]
  calc
    _ ≤ ∑ k ∈ s, (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ k :=
      Finset.sum_le_sum fun k hk => bin_weight hd hp (mem_filter.mp hk).2
    _ ≤ ∑ k ∈ range (m + 1), (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul (by exact_mod_cast hι) hgeo (by positivity) (by positivity)

theorem pool_card (hd : 0 < d) (hp : log (d : ℝ) ≤ log 4 * P)
    (hι : Fintype.card ι ≤ m) :
    ((pool ι P d m).card : ℝ) ≤ (64 * exp 2) ^ m := by
  let u : Entry ι → ℝ := fun e => (1 / 64 : ℝ) ^ e.2.2.1
  let A := alphabet ι P d m
  have hu (e : Entry ι) : 0 ≤ u e := by unfold u; positivity
  have hsub : pool ι P d m ⊆ A.powerset := Finset.filter_subset _ _
  have hmass : (∑ e ∈ A, u e) ≤ (m : ℝ) * 2 := alphabet_weight hd hp hι
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1 / 64 : ℝ) ^ m)
  calc
    _ = ∑ _ ∈ pool ι P d m, (1 / 64 : ℝ) ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ pool ι P d m, ∏ e ∈ S, u e := by
      refine Finset.sum_le_sum fun S hS => ?_
      unfold u
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hS).2
    _ ≤ ∑ S ∈ A.powerset, ∏ e ∈ S, u e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        Finset.prod_nonneg (fun e _ => hu e)
    _ = ∏ e ∈ A, (1 + u e) := (Finset.prod_one_add _).symm
    _ ≤ ∏ e ∈ A, exp (u e) := Finset.prod_le_prod₀ (fun e _ => add_nonneg zero_le_one (hu e))
      fun e _ => by simpa only [add_comm] using Real.add_one_le_exp (u e)
    _ ≤ exp ((m : ℝ) * 2) := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hmass
    _ = _ := by
      rw [Real.exp_nat_mul, ← mul_pow, show 64 * exp 2 * (1 / 64) = exp 2 by ring]

end Unity.LeafHeavy
end
