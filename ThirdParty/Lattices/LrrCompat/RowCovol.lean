module

public import LrrCompat.TensorLift

@[expose] public section
namespace QL.RowCovol

open Euclid Finset Submodule CoordinateProjector TensorLift
open scoped BigOperators Classical
noncomputable section

variable {R J : Type} [Fintype R]

def rowMap (r : R) : E (R × J) →ₗ[ℝ] E J :=
  { toFun := fun x => row x r
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem norm_rowMap_le [Fintype J] (r : R) (x : E (R × J)) : ‖rowMap r x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  exact single_le_sum (s := univ) (fun (t : R) _ => sum_nonneg (fun (j : J) _ => sq_nonneg (x (t,j)))) (mem_univ r)

def rowLattice (M : Submodule ℤ (E J)) : Submodule ℤ (E (R × J)) :=
  tensorBy (vecTensor R J) (integers (I := R)) M

variable [DecidableEq R]

theorem contains_iff (M : Submodule ℤ (E J)) (x : E (R × J)) :
    x ∈ rowLattice M ↔ ∀ r, rowMap r x ∈ M :=
  tensor_ambient_rows M x

variable [Fintype J]

theorem coproduct_bound {M : Submodule ℤ (E J)} (hM : IsDiscreteLattice M)
    {a : ℝ} (ha : 0 < a) (h : ∀ U ≤ M, a ^ latticeRank U ≤ covolume U) :
    ∀ W ≤ rowLattice (R := R) M, a ^ latticeRank W ≤ covolume W := by
  classical
  have hT := isTensor_vecTensor.isLat_tensorBy (integers_lat (I := R)) hM
  have hsub (S : Finset R) : ∀ W ≤ rowLattice (R := R) M,
      (∀ x ∈ W, ∀ r ∉ S, rowMap r x = 0) → a ^ latticeRank W ≤ covolume W := by
    induction S using Finset.induction_on with
    | empty =>
      intro W hW hz
      have hW' : W = ⊥ := by
        ext x
        constructor
        · intro hx
          rw [Submodule.mem_bot]
          apply WithLp.ofLp_injective 2
          funext ⟨r,j⟩
          exact congrArg (fun y : E J => y j) (hz x hx r (notMem_empty r))
        · exact fun hx => (show (⊥ : Submodule ℤ (E (R × J))) ≤ W from bot_le) hx
      rw [hW']
      simp [latticeRank]
    | @insert r S hr ih =>
      intro W hW hz
      let f := rowMap (J := J) r
      let Z := W ⊓ (LinearMap.ker f).restrictScalars ℤ
      have hZ : IsSaturated Z W := isSaturated_inf W (LinearMap.ker f)
      have hW' := hT.mono hW
      have hZ' : a ^ latticeRank Z ≤ covolume Z := by
        apply ih Z (inf_le_left.trans hW)
        intro x hx t ht
        by_cases he : t=r
        · subst t
          exact hx.2
        · exact hz x hx.1 t (by simp [he,ht])
      have hle : linearImage f W ≤ M := by
        rintro _ ⟨x,hx,rfl⟩
        exact (contains_iff M x).mp (hW hx) r
      have hI := h _ hle
      have hId := hM.mono hle
      have hquot := hW'.covol_linearImage_le_along hId (t := 1)
        (fun x _ => by simpa only [one_mul] using norm_rowMap_le r x)
      have hrk := hW'.rk_linearImage_add f
      have hrkq := hZ.rk_along_add hW'
      change latticeRank (linearImage f W) + latticeRank Z = latticeRank W at hrk
      have hrk' : latticeRank (linearImage f W) = latticeRank (quotientLattice Z W) :=
        Nat.add_right_cancel (hrk.trans hrkq.symm)
      rw [hZ.covol_eq_mul hW',← hrkq,pow_add,mul_comm (a ^ latticeRank (quotientLattice Z W))]
      refine mul_le_mul hZ' ?_ (by positivity) (hW'.mono hZ.le).covol_pos.le
      rw [← hrk']
      exact hI.trans (by simpa only [one_pow,one_mul,Z] using hquot)
  intro W hW
  apply hsub univ W hW
  simp

end
end QL.RowCovol
