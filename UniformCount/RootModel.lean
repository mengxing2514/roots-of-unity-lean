import UniformCount.RootModelBase
import UniformCount.RootTransferRows
import Mathlib.Data.Nat.Log

/-! Minimality in the shuffled model and its specialization to complex root rows. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C : Type}

section Row
variable [Group G] (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)

/-- A sum along any set of columns of the original row, in shuffled coordinates. -/
theorem sum_slotWeight_image (w : World R K S G C) (r : R) (J : Finset K) :
    (∑ i ∈ J.image (rowSlot a w r), slotWeight a z ρ acoef w i) =
      ∑ j ∈ J, acoef j * (ρ (w.1.2.1 r) * ρ (z (w.1.1 r) j)) := by
  rw [sum_image (rowSlot_injective a w r).injOn]
  simp only [slotWeight, shuffled, rowSlot_snd, src_rowSlot, map_mul]

variable [Fintype R] [Fintype K]

omit [Group G] in
theorem image_columns_eq_of_subset {w : World R K S G C} {r : R} {I : Finset (R × K)}
    (hI : I ⊆ rowSlots a w r) :
    (I.image Prod.snd).image (rowSlot a w r) = I := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    rw [← mem_rowSlots.mp (hI hx), rowSlot_src]
    exact hx
  · intro hi
    refine mem_image.mpr ⟨i.2, mem_image_of_mem _ hi, ?_⟩
    rw [← mem_rowSlots.mp (hI hi), rowSlot_src]

/-- Shuffling preserves the zero sum and excludes all nonempty proper zero subsums
inside any single source row. -/
theorem rowSlots_minimal (hz : ∀ s, ValidRow acoef (ρ ∘ z s))
    (w : World R K S G C) (r : R) :
    (∑ i ∈ rowSlots a w r, slotWeight a z ρ acoef w i) = 0 ∧
      ∀ I : Finset (R × K), I.Nonempty → I ⊂ rowSlots a w r →
        (∑ i ∈ I, slotWeight a z ρ acoef w i) ≠ 0 := by
  have hρ (g : G) : ρ g ≠ 0 := by
    intro h
    have he := map_mul ρ g g⁻¹
    rw [mul_inv_cancel, map_one, h, zero_mul] at he
    exact one_ne_zero he
  have hrow := (hz (w.1.1 r)).scale (hρ (w.1.2.1 r))
  constructor
  · rw [rowSlots_eq_image, sum_slotWeight_image]
    exact hrow.1
  · intro I hI hsub
    have he := image_columns_eq_of_subset a hsub.1
    have hproper : I.image Prod.snd ≠ univ := by
      intro h
      rw [h, ← rowSlots_eq_image] at he
      exact hsub.2 he.subset
    rw [← he, sum_slotWeight_image]
    exact hrow.2 _ (hI.image _) hproper

end Row

section Roots
variable {n : ℕ} (acoef : Fin (n+1) → ℂ) (m : ℕ)

/-- The finite normalized rows supply the solution alphabet in the trial. -/
def rootZ : RootSolution acoef m → Fin (n+1) → rootsOfUnity m ℂ := fun s => s.val

theorem rootZ_injective : Function.Injective
    (fun p : RootSolution acoef m × rootsOfUnity m ℂ =>
      fun i => p.2 * rootZ acoef m p.1 i) :=
  rotatedRow_injective acoef m

theorem rootZ_valid (s : RootSolution acoef m) :
    ValidRow acoef (rootHom m ∘ rootZ acoef m s) := s.property.2

theorem root_base_recovery_injective (p : R → C) :
    Function.Injective (fun b : Base R (Fin (n+1)) (RootSolution acoef m) (rootsOfUnity m ℂ) =>
      (shuffled (Fin.last n) (rootZ acoef m) (b,p), src (Fin.last n) (b,p), b.2.2 (Fin.last n))) :=
  base_recovery_injective (Fin.last n) (rootZ acoef m) (rootZ_injective acoef m) p

theorem root_rowSlots_minimal [Fintype R]
    (w : World R (Fin (n+1)) (RootSolution acoef m) (rootsOfUnity m ℂ) C) (r : R) :
    (∑ i ∈ rowSlots (Fin.last n) w r,
      slotWeight (Fin.last n) (rootZ acoef m) (rootHom m) acoef w i) = 0 ∧
      ∀ I : Finset (R × Fin (n+1)), I.Nonempty → I ⊂ rowSlots (Fin.last n) w r →
        (∑ i ∈ I, slotWeight (Fin.last n) (rootZ acoef m) (rootHom m) acoef w i) ≠ 0 :=
  rowSlots_minimal (Fin.last n) (rootZ acoef m) (rootHom m) acoef
    (rootZ_valid acoef m) w r

end Roots

/-- Choosing the largest power of two that fits m/k rows. -/
theorem exists_dyadic_rows {k m : ℕ} (hk : 0 < k) (hm : k ≤ m) :
    ∃ J : ℕ, 2 ^ J * k ≤ m ∧ m < 2 * (2 ^ J * k) := by
  have hdiv : 0 < m / k := Nat.div_pos hm hk
  refine ⟨Nat.log 2 (m / k), (Nat.le_div_iff_mul_le hk).mp
    (Nat.pow_log_le_self 2 hdiv.ne'), ?_⟩
  have h := (Nat.div_lt_iff_lt_mul hk).mp
    (Nat.lt_pow_succ_log_self (b := 2) (by decide) (m / k))
  rwa [pow_succ', mul_assoc] at h

theorem card_dyadic_rows (J : ℕ) :
    Fintype.card (Fin (2 ^ J)) = Fintype.card (Word J) := by
  rw [Fintype.card_fin, card_word]

end UniformCount.Trial
