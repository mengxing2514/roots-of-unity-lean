module

public import UnityRelations.LeafPotentialDefs

/-! # The increase in cost from one more linear condition -/

@[expose] public section
noncomputable section
namespace Unity.LeafPotential
open Unity.Correlation Unity.LeafShift

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {P : ℕ} {x : G} {y : ℂ}

theorem log_F_joint (a : ι → G) (b : ι → ℂ) (hP : 2 ≤ P) :
    Real.log (F (joint a b) (t P) 0) = Real.log (F a (t P) 0) - delta a b P := by
  have h : 0 < F (joint a b) (t P) (0,0) := F_origin _ hP
  rw [delta, prob, Real.log_div h.ne' (F_origin a hP).ne']
  change Real.log (F (joint a b) (t P) (0,0)) = _
  ring

theorem E_joint_sub (a : ι → G) (b : ι → ℂ) (hP : 2 ≤ P)
    (hx : 0 < F a (t P) x) (hxy : 0 < F (joint a b) (t P) (x,y)) :
    E (joint a b) P (x,y) - E a P x =
      Real.log (prob a b (t P) 0 0) - Real.log (prob a b (t P) x y) := by
  rw [E, E, log_F_joint a b hP, delta]
  have h : Real.log (prob a b (t P) x y) =
      Real.log (F (joint a b) (t P) (x,y)) - Real.log (F a (t P) x) :=
    Real.log_div hxy.ne' hx.ne'
  rw [h]
  ring

theorem E_joint_ge [IsAddTorsionFree G] (a : ι → G) (b : ι → ℂ) (hP : 2 ≤ P)
    (hx : 0 < F a (t P) x) (hxy : 0 < F (joint a b) (t P) (x,y)) :
    E a P x ≤ E (joint a b) P (x,y) := by
  rw [← sub_nonneg, E_joint_sub a b hP hx hxy]
  exact sub_nonneg.mpr (Real.log_le_log (div_pos hxy hx)
    (prob_le a b (t_nonneg hP) (t_lt_one hP) hx y))

end Unity.LeafPotential
end
