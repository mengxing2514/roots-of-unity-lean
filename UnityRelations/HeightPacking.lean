module

public import UnityRelations.HeightPackingRadius

/-! Uniform bound for independent sets of squarefree-order roots with
bounded digits. In place of a Euclidean volume estimate, we use the
rounded triangular contrasts and a finite product of integer weights. -/

@[expose] public section
noncomputable section

namespace Unity.HeightPacking

open Finset Real Unity.CyclotomicSlice
open scoped Classical

namespace Code

variable {m y : ℕ} {b : ℝ}

/-- Extend a digit string by zero outside the selected subset of roots. -/
def digits (C : Code m b) (S : Finset ℂ) (a : S → Fin (y+1)) (i : C.I) : ℤ :=
  if h : (C.e i : ℂ) ∈ S then (a ⟨C.e i, h⟩).val else 0

theorem digit_bound (C : Code m b) (S : Finset ℂ) (a : S → Fin (y+1)) (i : C.I) :
    |(C.digits S a i : ℝ)| ≤ ((y+1 : ℕ) : ℝ) := by
  unfold digits
  split
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Nat.le_of_lt (Fin.isLt _))
  · rw [Int.cast_zero, abs_zero]
    exact Nat.cast_nonneg _

theorem digit_sum (C : Code m b) (S : Finset ℂ) (hs : ∀ z ∈ S, z ^ m = 1)
    (a : S → Fin (y+1)) :
    linearSum C.e (C.digits S a) = ∑ z : S, ((a z).val : ℂ) * (z : ℂ) := by
  let pick (z : S) : C.I := C.e.symm ⟨z.val, hs _ z.property⟩
  have he (z : S) : (C.e (pick z) : ℂ) = z.val := by simp [pick]
  have hi : Function.Injective pick := by
    intro u v h
    exact Subtype.ext ((he u).symm.trans ((congrArg (fun i => (C.e i : ℂ)) h).trans (he v)))
  have ho (i) (_ : i ∈ univ) (h : i ∉ univ.image pick) :
      (C.digits S a i : ℂ) * (C.e i : ℂ) = 0 := by
    have hz : (C.e i : ℂ) ∉ S := by
      intro hz
      apply h
      refine mem_image.mpr ⟨⟨C.e i,hz⟩, mem_univ _, ?_⟩
      exact C.e.symm_apply_apply i
    simp [digits, hz]
  rw [linearSum, ← sum_subset (subset_univ (univ.image pick)) ho, sum_image hi.injOn]
  refine sum_congr rfl fun z _ => ?_
  have hv : C.digits S a (pick z) = ((a z).val : ℤ) := by
    have hz : (C.e (pick z) : ℂ) ∈ S := (he z).symm ▸ z.property
    rw [digits, dite_eq_left hz]
    rw [show (⟨(C.e (pick z) : ℂ),hz⟩ : S) = z from Subtype.ext (he z)]
  rw [hv, he, Int.cast_natCast]

end Code

/-- If all prime factors of m are at most y then every subset of its
roots with distinct digit sums has size O(φ(m)), with absolute constant 32. -/
theorem card_le (m y : ℕ) (hm : Squarefree m) (hy : 2 ≤ y)
    (hp : ∀ p ∈ m.primeFactors, p ≤ y) (S : Finset ℂ) (hs : ∀ z ∈ S, z ^ m = 1)
    (hind : Function.Injective (fun a : (z : S) → Fin (y+1) =>
      ∑ z : S, ((a z).val : ℂ) * (z : ℂ))) :
    S.card ≤ 32 * m.totient := by
  obtain ⟨C⟩ := Code.exists_squarefree hm
  let encode (a : S → Fin (y+1)) := C.rounded (C.digits S a)
  have hi : Function.Injective encode := by
    intro a b hab
    have he := C.rounded_injective_sum (x := C.digits S a) (y := C.digits S b) hab
    rw [C.digit_sum S hs, C.digit_sum S hs] at he
    exact hind he
  let Y := ((y+1 : ℕ) : ℝ)
  have hY : 2 ≤ Y := by unfold Y; exact_mod_cast (show 2 ≤ y+1 by omega)
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hh : (m : ℝ) ≤ Y^2 * m.totient := by
    have h₀ : (m : ℝ) ≤ (y : ℝ) * m.totient := by
      exact_mod_cast order_le_totient (by omega : 1 ≤ y) hp
    refine h₀.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    unfold Y
    rw [Nat.cast_succ]
    nlinarith
  have hb : load m.primeFactors ≤ 4 * Real.log Y := by
    refine (load_le (y := y) (by omega) (fun p h => (Nat.mem_primeFactors.mp h).1) hp).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith)
      (by unfold Y; rw [Nat.cast_succ]; linarith)) (by norm_num)
  have hc := code_card encode hi (fun a => C.rounded_cost hY hh hb _ (C.digit_bound S a))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← Real.log_pow,
    Real.exp_log (by positivity : 0 < Y ^ (32 * m.totient))] at hc
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < y+1)).mp
  unfold Y at hc
  exact_mod_cast hc

end Unity.HeightPacking
