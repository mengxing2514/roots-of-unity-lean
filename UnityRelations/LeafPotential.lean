module

public import UnityRelations.LeafPotentialExpand
public import UnityRelations.LeafPotentialCost
public import UnityRelations.LeafPotentialJoint

/-! # Updating the cost when a leaf introduces new coefficients -/

@[expose] public section
noncomputable section
namespace Unity.LeafPotential
open Unity.Correlation Unity.LeafShift

variable {ι J G : Type*} [Fintype ι] [Fintype J] [AddCommGroup G] {P : ℕ} {x : G} {y : ℂ}

theorem F_free_pos (a : ι → G) (J : Type*) [Fintype J] (hP : 2 ≤ P)
    (hx : 0 < F a (t P) x) : 0 < F (free a J) (t P) x := by
  rw [F_free a J hP]
  have : 0 < P := by omega
  positivity

theorem E_free (a : ι → G) (J : Type*) [Fintype J] (hP : 2 ≤ P)
    (hx : 0 < F a (t P) x) : E (free a J) P x = E a P x := by
  have hp : 0 < P := by omega
  have hw : 0 < ((P : ℝ)^12)^Fintype.card J := by positivity
  rw [E, E, F_free a J hP, F_free a J hP, Real.log_mul (F_origin a hP).ne' hw.ne',
    Real.log_mul hx.ne' hw.ne']
  ring

omit [Fintype ι] [Fintype J] in
theorem joint_free (a : ι → G) (b : ι → ℂ) (Q : J → ℂ) :
    joint (free a J) (Sum.elim b Q) = col a b Q := by
  funext i
  cases i <;> rfl

/-- Free variables cancel from the log ratio. Imposing the new condition
can only increase that ratio. -/
theorem E_col_ge [IsAddTorsionFree G] (a : ι → G) (b : ι → ℂ) (Q : J → ℂ)
    (hP : 2 ≤ P) (hx : 0 < F a (t P) x)
    (hxy : 0 < F (col a b Q) (t P) (x,y)) :
    E a P x ≤ E (col a b Q) P (x,y) := by
  rw [← joint_free] at hxy ⊢
  rw [← E_free a J hP hx]
  exact E_joint_ge _ _ hP (F_free_pos a J hP hx) hxy

theorem log_F_col_le (a : ι → G) (b : ι → ℂ) (Q : J → ℂ) (hP : 2 ≤ P) :
    Real.log (F (col a b Q) (t P) 0) ≤
      Real.log (F a (t P) 0) - delta a b P + 12 * (Fintype.card J : ℝ) * Real.log P := by
  have hp : 0 < P := by omega
  have hw : 0 < ((P : ℝ)^12)^Fintype.card J := by positivity
  have h := Real.log_le_log (F_origin _ hP) (F_col_le a b Q hP)
  rw [Real.log_mul (F_origin _ hP).ne' hw.ne', log_F_joint a b hP, Real.log_pow,
    Real.log_pow, Nat.cast_ofNat] at h
  exact h.trans_eq (by ring)

end Unity.LeafPotential
end
