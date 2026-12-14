module

public import UnityRelations.IsotropicRowsPad
public import UnityRelations.IsotropicMinorDefs

/-!
# Removing the common right transformation

Applying the same linear map to each of the three column blocks commutes
with sampling. Independence of the transformed rows therefore gives
independence before the transformation.
-/

@[expose] public section
noncomputable section

namespace Unity.IsotropicMinor
open Unity.IsotropicRows Unity.ProgressionVariance Finset

variable {m r : ℕ}

private def right (U : Matrix (Fin r) (Fin r) ℂ) :
    (Fin 3 × Fin r → ℂ) →ₗ[ℂ] (Fin 3 × Fin r → ℂ) where
  toFun w ui := ∑ i, w (ui.1, i) * U i ui.2
  map_add' w t := by
    funext ui
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a w := by
    funext ui
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem unit_of_independent {s : Finset (ℕ × ℕ)} {A B C : ZMod m}
    {X : Matrix (ZMod m)ˣ (Fin r) ℂ} (hi : LinearIndepOn ℂ (raw (pad X) A B C) ↑s)
    {jk : ℕ × ℕ} (hj : jk ∈ s) : IsUnit (point A B C jk.1 jk.2) := by
  by_contra h
  apply hi.ne_zero hj
  funext ui
  simp [raw, pad_nonunit _ _ h]

theorem pad_right (X : Matrix (ZMod m)ˣ (Fin r) ℂ) (U : Matrix (Fin r) (Fin r) ℂ)
    (n : ZMod m) (i : Fin r) : pad (X * U) n i = ∑ l, pad X n l * U l i := by
  by_cases h : IsUnit n
  · rw [← h.unit_spec]
    simp only [pad_unit, Matrix.mul_apply]
  · simp only [pad_nonunit _ _ h, zero_mul, sum_const_zero]

private theorem raw_right (X : Matrix (ZMod m)ˣ (Fin r) ℂ)
    (U : Matrix (Fin r) (Fin r) ℂ) (A B C : ZMod m) :
    right U ∘ raw (pad X) A B C = raw (pad (X * U)) A B C := by
  funext jk ui
  change (∑ i, raw (pad X) A B C jk (ui.1, i) * U i ui.2) = _
  by_cases h0 : ui.1 = 0
  · simp only [raw, h0, ↓reduceIte, pad_right]
  by_cases h1 : ui.1 = 1
  · simp only [raw, h1, one_ne_zero, ↓reduceIte, pad_right, Finset.mul_sum, mul_assoc]
  · simp only [raw, h0, h1, ↓reduceIte, pad_right, Finset.mul_sum, mul_assoc]

theorem unscale (X : Matrix (ZMod m)ˣ (Fin r) ℂ) (c : (ZMod m)ˣ → ℂ)
    (U : Matrix (Fin r) (Fin r) ℂ) (A B C : ZMod m) (s : Finset (ℕ × ℕ))
    (hi : LinearIndepOn ℂ (raw (pad (Matrix.of fun n i => c n * (X * U) n i)) A B C) ↑s) :
    LinearIndepOn ℂ (raw (pad (rows c X)) A B C) ↑s := by
  apply LinearIndepOn.of_comp (right U)
  rw [raw_right, rows_mul]
  exact hi

end Unity.IsotropicMinor
end
