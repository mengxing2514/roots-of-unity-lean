module

public import UnityRelations.IsotropicRowsBasic
import Mathlib.Tactic.Linarith

/-!
# A bounded potential on orthonormal column systems

The potential is the sum of the logarithms of the absolute values of the
chosen maximal minors. A coarse bound on each minor suffices, since only
an approximate supremum is needed.
-/

@[expose] public section

namespace Unity.IsotropicRows

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]

variable {X Y : Matrix J ι ℂ}

def potential (e : J → ι ↪ J) (Y : Matrix J ι ℂ) : ℝ :=
  ∑ b, log ‖(Y.submatrix (e b) id).det‖

omit [Fintype ι] in
private theorem entry_le_one (h : Yᴴ * Y = 1) (j : J) (i : ι) : ‖Y j i‖ ≤ 1 := by
  have hdiag := congrArg (fun A => A i i) h
  have hsq : ∑ b, ‖Y b i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    refine Eq.trans ?_ hdiag
    apply Finset.sum_congr rfl
    intro b _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def, mul_comm]
  have hle : ‖Y j i‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun b => ‖Y b i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq hsq
  nlinarith only [hle]

private theorem minor_bound (h : Yᴴ * Y = 1) (e : ι ↪ J) :
    ‖(Y.submatrix e id).det‖ ≤ (Fintype.card ι).factorial := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hsum : (∑ _ : Equiv.Perm ι, (1 : ℝ)) = (Fintype.card ι).factorial := by
    simp [Fintype.card_perm]
  refine le_trans ?_ hsum.le
  refine Finset.sum_le_sum fun σ _ => ?_
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
  rw [norm_mul, hsign, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => entry_le_one h (e (σ i)) i)

theorem near_sup [Nonempty J] (e : J → ι ↪ J) (he : ∀ b, (X.submatrix (e b) id).det ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : Matrix J ι ℂ, Reach X Y ∧ Yᴴ * Y = 1 ∧
      ∀ Z : Matrix J ι ℂ, Reach X Z → Zᴴ * Z = 1 → potential e Z < potential e Y + δ := by
  let S : Set ℝ := {a | ∃ Y : Matrix J ι ℂ, Reach X Y ∧ Yᴴ * Y = 1 ∧ potential e Y = a}
  have hne : S.Nonempty := by
    obtain ⟨b⟩ := ‹Nonempty J›
    obtain ⟨W, hw, ht⟩ := whiten (e b) (he b)
    refine ⟨_, X * W, ⟨fun _ => 1, W, fun _ => one_ne_zero, hw, ?_⟩, ht, rfl⟩
    ext j i
    rw [rows_apply, one_mul]
  have hb : BddAbove S := by
    refine ⟨∑ _ : J, ((Fintype.card ι).factorial : ℝ), ?_⟩
    rintro _ ⟨Y, hy, ht, rfl⟩
    refine Finset.sum_le_sum fun b _ => ?_
    have hd := norm_pos_iff.mpr (hy.minor (e b) (he b))
    exact (Real.log_le_sub_one_of_pos hd).trans
      ((sub_le_self _ zero_le_one).trans (minor_bound ht (e b)))
  obtain ⟨_, ⟨Y, hy, ht, rfl⟩, hl⟩ := exists_lt_of_lt_csSup hne
    (sub_lt_self (sSup S) hδ)
  refine ⟨Y, hy, ht, ?_⟩
  intro Z hz hu
  have hle := le_csSup hb (show potential e Z ∈ S from ⟨Z, hz, hu, rfl⟩)
  linarith only [hl, hle]

end

end Unity.IsotropicRows
