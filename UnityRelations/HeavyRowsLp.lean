module

public import UnityRelations.HeavyRowsBasic
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

noncomputable section
namespace Unity.HeavyRows

open Finset Filter
open scoped Classical

variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {d p q l : ℕ}

theorem root_le_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    a ^ (1 / (p : ℝ)) ≤ b ↔ a ≤ b ^ p := by
  rw [one_div]
  constructor
  · intro h
    have h' := pow_le_pow_left₀ (Real.rpow_nonneg ha _) h p
    rwa [Real.rpow_inv_natCast_pow ha hp.ne'] at h'
  · intro h
    have h' := Real.rpow_le_rpow ha h (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p))
    rwa [Real.pow_rpow_inv_natCast hb hp.ne'] at h'

private theorem finite_minkowski {X Y : Type*} (hp : 0 < p)
    (u : X → Y → ℝ) (B : X → ℝ) (hu : ∀ x y, 0 ≤ u x y)
    (s : Finset Y) (hB : ∀ x, (∑ y ∈ s, u x y ^ p) ^ (1 / (p : ℝ)) ≤ B x)
    (t : Finset X) :
    (∑ y ∈ s, (∑ x ∈ t, u x y) ^ p) ^ (1 / (p : ℝ)) ≤ ∑ x ∈ t, B x := by
  induction t using Finset.induction_on with
  | empty =>
    have hp' : (p : ℝ)⁻¹ ≠ 0 := by positivity
    simp [zero_pow hp.ne', Real.zero_rpow hp']
  | @insert x t hx ih =>
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_of_lt hp)
    have h := Real.Lp_add_le_of_nonneg s (f := u x) (g := fun y => ∑ z ∈ t, u z y) hp'
      (fun y _ => hu x y) (fun y _ => sum_nonneg fun z _ => hu z y)
    simp only [Real.rpow_natCast] at h
    simp only [sum_insert hx]
    exact h.trans (add_le_add (hB x) ih)

/-- A discrete Minkowski inequality with a summable row bound. First
restrict both indices to finite sets. Let the inner sum increase, and
then use the uniform bound on every finite outer sum. -/
theorem tsum_minkowski {X Y : Type*} (hp : 0 < p)
    (u : X → Y → ℝ) (B : X → ℝ) (hu : ∀ x y, 0 ≤ u x y)
    (hs : ∀ y, Summable (fun x => u x y)) (hB : ∀ x, 0 ≤ B x) (hBs : Summable B)
    (hb : ∀ x (s : Finset Y), (∑ y ∈ s, u x y ^ p) ^ (1 / (p : ℝ)) ≤ B x) :
    Summable (fun y => (∑' x, u x y) ^ p) ∧
    (∑' y, (∑' x, u x y) ^ p) ^ (1 / (p : ℝ)) ≤ ∑' x, B x := by
  have h0 (y) : 0 ≤ (∑' x, u x y) ^ p := pow_nonneg (tsum_nonneg fun x => hu x y) _
  have htotal : 0 ≤ ∑' x, B x := tsum_nonneg hB
  have hh (s : Finset Y) : ∑ y ∈ s, (∑' x, u x y) ^ p ≤ (∑' x, B x) ^ p := by
    have hl := tendsto_finsetSum (f := fun y (t : Finset X) => (∑ x ∈ t, u x y) ^ p)
      (a := fun y => (∑' x, u x y) ^ p) (x := atTop) s
      (fun y _ => (hs y).hasSum.pow p)
    apply le_of_tendsto hl
    filter_upwards with t
    apply (root_le_iff (sum_nonneg fun y _ => pow_nonneg (sum_nonneg fun x _ => hu x y) _)
      htotal hp).mp
    exact (finite_minkowski hp u B hu s (fun x => hb x s) t).trans
      (hBs.sum_le_tsum t (fun x _ => hB x))
  exact ⟨summable_of_sum_le h0 hh,
    (root_le_iff (tsum_nonneg h0) htotal hp).mpr (Real.tsum_le_of_sum_le h0 hh)⟩

end Unity.HeavyRows
end
