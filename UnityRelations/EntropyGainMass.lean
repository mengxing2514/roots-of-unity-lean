module

public import UnityRelations.EntropyGainLaw
public import Mathlib.LinearAlgebra.Pi

/-! The one-copy affine mass bound and the normalized Gibbs distribution. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise

namespace Unity.EntropyGain

variable {G : Type*} [AddCommGroup G]

theorem dimension_linearEquiv {E : Type*} [AddCommGroup E] [DecidableEq E]
    (e : G ≃ₗ[ℤ] E) (S : Finset G) : dimension (S.image e) = dimension S := by
  rw [dimension, dimension, coe_image]
  have hmap : (vectorSpan ℤ (S : Set G)).map e.toLinearMap =
      vectorSpan ℤ (e '' (S : Set G)) :=
    e.toLinearMap.toAffineMap.map_vectorSpan
  rw [← hmap, LinearEquiv.finrank_map_eq]

theorem AffineMass.single {ℓ : G → ℝ} {r : ℕ} {b : ℝ}
    (h : AffineMass ℓ r b) (S : Finset G) :
    partition S ℓ r ≤ Real.exp (b * dimension S) := by
  classical
  let e := (LinearEquiv.funUnique (Fin 1) ℤ G).symm
  have hm := h 1 (S.image e)
  rw [dimension_linearEquiv, sum_image e.injective.injOn] at hm
  refine le_trans (le_of_eq ?_) hm
  unfold partition
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.sum_univ_one]
  rfl

variable [DecidableEq G]

theorem dimension_sub_self (S : Finset G) : dimension (S - S) = dimension S := by
  suffices hs : vectorSpan ℤ (↑(S - S) : Set G) = vectorSpan ℤ (S : Set G) by
    rw [dimension, dimension, hs]
  apply le_antisymm
  · rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hx (x : G) (h : x ∈ S - S) : x ∈ vectorSpan ℤ (S : Set G) := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp h
      exact vsub_mem_vectorSpan ℤ (s := (S : Set G)) ha hb
    exact (vectorSpan ℤ (S : Set G)).sub_mem (hx u hu) (hx v hv)
  · rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have h₁ : u - v ∈ S - S := sub_mem_sub hu hv
    have h₂ : u - u ∈ S - S := sub_mem_sub hu hu
    have hs : (u - v) - (u - u) ∈ vectorSpan ℤ (↑(S - S) : Set G) :=
      vsub_mem_vectorSpan ℤ (s := (↑(S - S) : Set G)) h₁ h₂
    simpa using hs

omit [AddCommGroup G] [DecidableEq G] in
theorem partition_pos {S : Finset G} (h : S.Nonempty) (ℓ : G → ℝ) (r : ℕ) :
    0 < partition S ℓ r :=
  sum_pos (fun _ _ => Real.exp_pos _) h

/-- Normalized weights for the variational comparison of two successive scales. -/
def gibbsWeight (S : Finset G) (ℓ : G → ℝ) (r : ℕ) (x : G) : ℝ :=
  Real.exp (-(r : ℝ) * ℓ x) / partition S ℓ r

omit [AddCommGroup G] [DecidableEq G] in
theorem gibbs_law {S : Finset G} (h : S.Nonempty) (ℓ : G → ℝ) (r : ℕ) :
    Law S (gibbsWeight S ℓ r) where
  pos _ _ := div_pos (Real.exp_pos _) (partition_pos h ℓ r)
  total := by
    simp only [gibbsWeight, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (partition_pos h ℓ r).ne'

omit [AddCommGroup G] [DecidableEq G] in
theorem gibbs_entropy {S : Finset G} (h : S.Nonempty) (ℓ : G → ℝ) (r : ℕ) :
    entropy S (gibbsWeight S ℓ r) = Real.log (partition S ℓ r) +
      (r : ℝ) * mean S (gibbsWeight S ℓ r) ℓ := by
  let p := gibbsWeight S ℓ r
  have hp : Law S p := gibbs_law h ℓ r
  calc
    _ = ∑ x ∈ S, (p x * Real.log (partition S ℓ r) + r * (p x * ℓ x)) := by
      unfold entropy mean
      refine sum_congr rfl fun x _ => ?_
      have he : Real.log (p x) = -(r : ℝ) * ℓ x - Real.log (partition S ℓ r) := by
        change Real.log (gibbsWeight S ℓ r x) = _
        rw [gibbsWeight, Real.log_div (Real.exp_pos _).ne' (partition_pos h ℓ r).ne',
          Real.log_exp]
      change p x * -Real.log (p x) = _
      rw [he]
      ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, hp.total, one_mul, mean]

/-- The entropy of the difference costs at most one copy of the mass
plus twice the expected energy. -/
theorem Law.diff_entropy_le {S : Finset G} {p : G → ℝ} (h : Law S p)
    (sym : Symmetric S) (even : ∀ x, p (-x) = p x) {ℓ : G → ℝ} (hs : Energy ℓ)
    {r : ℕ} {b : ℝ} (mass : AffineMass ℓ r b) :
    diffEntropy S p ≤ b * dimension S + 2 * (r : ℝ) * mean S p ℓ := by
  have hm := mass.single (S - S)
  rw [dimension_sub_self] at hm
  refine (h.difference.gibbs ℓ _ (r : ℝ) hm).trans ?_
  have hu := mul_le_mul_of_nonneg_left (h.mean_difference_le sym even hs) (Nat.cast_nonneg r)
  linarith

end Unity.EntropyGain
