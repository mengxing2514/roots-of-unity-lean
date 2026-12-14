module

public import UnityRelations.LeafHeavyRows
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficient energy of the residual rows

The coefficients on a root of multiplicity k contribute at most H² k².
The light part has k at most P². Cauchy–Schwarz for the q summands gives
the required sixth power bound when q is at most P.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafHeavy
open Unity.MiddleScan Finset
open scoped Classical

variable {ι : Type*} {m P H d q : ℕ}

/-- The whole collection of low roots, including those of smaller order. -/
abbrev Low (d : ℕ) := CyclotomicSlice.R d

theorem coordinates [Fintype (Low d)] (M : Row) (h : ∀ z ∈ M, z.1 ^ d = 1) :
    value M = ∑ x : Low d, (coeff M x : ℂ) * (x : ℂ) ∧
      (∑ x : Low d, mult M x) = M.card := by
  let S := univ.image (Subtype.val : Low d → ℂ)
  have hs (z) (hz : z ∈ M) : z.1 ∈ S := mem_image.mpr ⟨⟨_, h z hz⟩, mem_univ _, rfl⟩
  have hsub (x) (hx : x ∈ M.map Prod.fst) : x ∈ S := by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact hs z hz
  constructor
  · rw [expansion M S hs, Finset.sum_image Subtype.val_injective.injOn]
  · have he : (∑ x ∈ S, mult M x) = M.card :=
      (Multiset.sum_count_eq_card hsub).trans (Multiset.card_map _ _)
    rwa [Finset.sum_image Subtype.val_injective.injOn] at he

private theorem one_root (M : Row) (x : ℂ) (h : ∀ z ∈ M, z.2.natAbs ≤ P)
    (hk : mult M x ≤ P ^ 2) :
    (coeff M x : ℝ) ^ 2 ≤ (P : ℝ) ^ 4 * mult M x := by
  have h₀ : (coeff M x).natAbs ^ 2 ≤ P ^ 4 * mult M x := by
    calc
      _ ≤ (P * mult M x) ^ 2 := Nat.pow_le_pow_left (coeff_bound x h) _
      _ = P ^ 2 * mult M x * mult M x := by ring
      _ ≤ P ^ 2 * P ^ 2 * mult M x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
      _ = _ := by ring
  have h' := Nat.cast_le (α := ℝ) |>.mpr h₀
  rwa [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Nat.cast_mul, Nat.cast_pow] at h'

variable [Fintype ι] [Fintype (Low d)]

theorem energy {L : ι → Row} (h : Valid d H m L) (hp : H ≤ P) :
    (∑ i, ∑ x : Low d, (coeff (light P L i) x : ℝ) ^ 2) ≤ (P : ℝ) ^ 4 * m := by
  rw [← h.total, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hb (z) (hz : z ∈ light P L i) : z.2.natAbs ≤ P :=
    (h.coeff i z (Multiset.mem_of_le (light_le P L i) hz)).2.trans hp
  have hr := coordinates (d := d) (light P L i)
    (fun z hz => h.root i z (Multiset.mem_of_le (light_le P L i) hz))
  calc
    _ ≤ ∑ x : Low d, (P : ℝ) ^ 4 * mult (light P L i) x :=
      sum_le_sum fun x _ => one_root _ x hb (light_count P L i x)
    _ = (P : ℝ) ^ 4 * (light P L i).card := by rw [← Finset.mul_sum, ← Nat.cast_sum, hr.2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Multiset.card_le_card (light_le P L i))) (by positivity)

private theorem sum_energy (a : Fin q → ι → Low d → ℤ)
    (ha : ∀ j, (∑ i, ∑ x, (a j i x : ℝ) ^ 2) ≤ (P : ℝ) ^ 4 * m) (hq : q ≤ P) :
    (∑ i, ∑ x, (((∑ j, a j i x) : ℤ) : ℝ) ^ 2) ≤ (P : ℝ) ^ 6 * m := by
  have hq' : (q : ℝ) ≤ P := by exact_mod_cast hq
  calc
    _ ≤ ∑ i, ∑ x, (q : ℝ) * ∑ j, (a j i x : ℝ) ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
      simpa only [Int.cast_sum, one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q => (1 : ℝ)) (fun j => (a j i x : ℝ))
    _ = (q : ℝ) * ∑ j, ∑ i, ∑ x, (a j i x : ℝ) ^ 2 := by
      simp only [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm (s := (univ : Finset (Fin q)))]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ (q : ℝ) * ∑ _ : Fin q, (P : ℝ) ^ 4 * m :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ha j) (by positivity)
    _ = (q : ℝ) ^ 2 * ((P : ℝ) ^ 4 * m) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ (P : ℝ) ^ 2 * ((P : ℝ) ^ 4 * m) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq' _) (by positivity)
    _ = _ := by ring

theorem qsum_energy (L : Fin q → ι → Row) (h : ∀ j, Valid d H m (L j)) (hp : H ≤ P)
    (hq : q ≤ P) :
    ∃ a : ι → Low d → ℤ,
      (∀ i, qsum (fun j => light P (L j)) i = ∑ x, (a i x : ℂ) * (x : ℂ)) ∧
      (∑ i, ∑ x, (a i x : ℝ) ^ 2) ≤ (P : ℝ) ^ 6 * m := by
  let a := fun j i (x : Low d) => coeff (light P (L j) i) x
  refine ⟨fun i x => ∑ j, a j i x, ?_, sum_energy a (fun j => energy (h j) hp) hq⟩
  intro i
  simp only [qsum, Finset.sum_apply, sums, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Low d)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (coordinates (d := d) (light P (L j) i) (fun z hz =>
    (h j).root i z (Multiset.mem_of_le (light_le _ _ _) hz))).1

end Unity.LeafHeavy
end
