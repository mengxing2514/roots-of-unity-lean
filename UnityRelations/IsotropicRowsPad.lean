module

public import UnityRelations.IsotropicRows
public import UnityRelations.ConjugateRows
public import UnityRelations.SampledRankDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Extension of the conjugate rows by zero

The nonzero rows are indexed by units. Padding gives the cyclic array
required for sampling, with the same Gram matrix and a row bound in
terms of the ratio of the order to its totient.
-/

@[expose] public section

namespace Unity.IsotropicRows

open Unity.FieldAxes Unity.ConjugateRows Unity.SampledRank Finset
open scoped Classical

noncomputable section

variable {m r : ℕ}

/-- Extend a matrix indexed by the units to every residue class. -/
def pad (Y : Matrix (ZMod m)ˣ (Fin r) ℂ) (n : ZMod m) (i : Fin r) : ℂ :=
  if h : IsUnit n then Y h.unit i else 0

@[simp] theorem pad_unit (Y : Matrix (ZMod m)ˣ (Fin r) ℂ) (u : (ZMod m)ˣ) (i : Fin r) :
    pad Y u i = Y u i := by simp [pad, u.isUnit]

theorem pad_nonunit (Y : Matrix (ZMod m)ˣ (Fin r) ℂ) (n : ZMod m)
    (hn : ¬IsUnit n) (i : Fin r) : pad Y n i = 0 := by simp [pad, hn]

variable [NeZero m]

theorem pad_inner (Y : Matrix (ZMod m)ˣ (Fin r) ℂ) (s t : Fin r) :
    (∑ n, star (pad Y n s) * pad Y n t) = ∑ u, star (Y u s) * Y u t := by
  let S := univ.image (Units.val : (ZMod m)ˣ → ZMod m)
  calc
    _ = ∑ n ∈ S, star (pad Y n s) * pad Y n t := by
      apply Eq.symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro n _ hn
      have hnu : ¬IsUnit n := fun h => hn (mem_image.mpr ⟨h.unit, mem_univ _, h.unit_spec⟩)
      rw [pad_nonunit Y n hnu t, mul_zero]
    _ = _ := by
      rw [Finset.sum_image Units.val_injective.injOn]
      simp only [pad_unit]

theorem pad_bound (Y : Matrix (ZMod m)ˣ (Fin r) ℂ)
    (hb : ∀ u, ∑ i, ‖Y u i‖ ^ 2 ≤ 4 * (Fintype.card (Fin r) : ℝ) / Fintype.card (ZMod m)ˣ) :
    RowBound (pad Y) ((m : ℝ) / m.totient) := by
  intro n
  by_cases h : IsUnit n
  · have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have ht : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
    have hu := hb h.unit
    rw [ZMod.card_units_eq_totient] at hu
    simp only [pad, h, ↓reduceDIte]
    exact hu.trans_eq (by field_simp)
  · simp only [pad_nonunit Y n h, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]
    positivity

theorem padded_balance (x : Fin r → F m) (hx : LinearIndependent ℚ x) (hr : 0 < r) :
    ∃ c : (ZMod m)ˣ → ℂ, ∃ U : Matrix (Fin r) (Fin r) ℂ, (∀ u, c u ≠ 0) ∧ U.det ≠ 0 ∧
      let v := pad (Matrix.of fun n i => c n * (matrix x * U) n i)
      Isotropic v ∧ RowBound v ((m : ℝ) / m.totient) := by
  obtain ⟨e, he, hc⟩ := balanced x hx
  obtain ⟨c, U, hcn, hu, hi, hb⟩ := balance (matrix x) e (by simpa using hr) he hc
  let Y := Matrix.of fun n i => c n * (matrix x * U) n i
  refine ⟨c, U, hcn, hu, ?_, pad_bound Y hb⟩
  intro s t
  exact (pad_inner Y s t).trans (hi s t)

end

end Unity.IsotropicRows
