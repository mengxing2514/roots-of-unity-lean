module

public import QL.Lattice.Euclid.Tensor
public import LrrCompat.CoordinateReduction

@[expose] public section

/-! Rows with coefficients in an arbitrary Euclidean lattice can
be decomposed along a fixed integral basis. Taking the kernel of a
linear operation on the other factor commutes with this decomposition. -/
namespace QL.TensorLift

open Euclid Matrix Submodule CoordinateProjector CoordinateReduction Finset
open scoped BigOperators Classical Pointwise
noncomputable section

variable {I J : Type}

def row (x : E (I × J)) (i : I) : E J :=
  WithLp.toLp 2 (fun j => x (i,j))

theorem row_apply (x : E (I × J)) (i : I) (j : J) : row x i j = x (i,j) := rfl

theorem vecTensor_apply (v : E I) (w : E J) (i : I) (j : J) :
    vecTensor I J v w (i,j) = v i * w j := rfl

variable [Fintype I]

def op (A : Matrix I I ℝ) : E (I × J) →ₗ[ℝ] E (I × J) :=
  { toFun := fun x => WithLp.toLp 2 (fun p => ∑ i, A p.1 i * x (i,p.2))
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective 2
      funext p
      change ∑ i, A p.1 i * (x (i,p.2)+y (i,p.2)) = _
      simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro c x
      apply WithLp.ofLp_injective 2
      funext p
      change ∑ i, A p.1 i * (c*x (i,p.2)) = c*∑ i,A p.1 i*x (i,p.2)
      simp_rw [mul_left_comm _ c,← Finset.mul_sum] }

def highMap (A : Matrix I I ℝ) : E I →ₗ[ℝ] E I :=
  (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm.toLinearMap.comp
    (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap)

theorem highMap_apply (A : Matrix I I ℝ) (v : E I) (i : I) :
    highMap A v i = ∑ j, A i j * v j := rfl

theorem op_apply (A : Matrix I I ℝ) (x : E (I × J)) (i : I) (j : J) :
    op A x (i,j) = ∑ k, A i k * x (k,j) := rfl

theorem op_vecTensor (A : Matrix I I ℝ) (v : E I) (w : E J) :
    op A (vecTensor I J v w) = vecTensor I J (highMap A v) w := by
  apply WithLp.ofLp_injective 2
  funext ⟨i,j⟩
  change op A (vecTensor I J v w) (i,j) = vecTensor I J (highMap A v) w (i,j)
  simp_rw [op_apply,vecTensor_apply,highMap_apply,← mul_assoc]
  rw [sum_mul]

theorem op_zero (A : Matrix I I ℝ) (c : E (I × J)) (p : I × J) :
    (op A c = 0) → (op A c) p = 0 := fun h => by rw [h]; rfl

def restrict (A : Matrix I I ℝ) (L : Submodule ℤ (E I)) : Submodule ℤ (E I) :=
  L ⊓ (LinearMap.ker (highMap A)).restrictScalars ℤ

section
variable [Fintype J]

theorem tensor_low_decompose {L : Submodule ℤ (E I)} {M : Submodule ℤ (E J)}
    (hL : IsDiscreteLattice L) {B : Type} [Fintype B] {b : B → E J} (hb : IsBasis b M)
    {x : E (I × J)} (hx : x ∈ tensorBy (vecTensor I J) L M) :
    ∃ v : B → E I, (∀ j, v j ∈ L) ∧ x = ∑ j, vecTensor I J (v j) (b j) := by
  obtain ⟨a,ha⟩ := exists_isBasis hL
  have hbasis := isTensor_vecTensor.isBasis ha hb
  rw [← hbasis.spannedLattice_eq,mem_spannedLattice] at hx
  obtain ⟨z,rfl⟩ := hx
  let v := fun j => ∑ i, (z (i,j) : ℝ) • a i
  refine ⟨v,?_ ,?_⟩
  · intro j
    rw [← ha.spannedLattice_eq,mem_spannedLattice]
    exact ⟨fun i => z (i,j),rfl⟩
  · rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [v,map_sum,LinearMap.sum_apply,(vecTensor I J).map_smul₂]

theorem tensor_restrict (L : Submodule ℤ (E I)) (M : Submodule ℤ (E J))
    (hL : IsDiscreteLattice L) (hM : IsDiscreteLattice M)
    (A : Matrix I I ℝ) :
    tensorBy (vecTensor I J) (restrict A L) M =
      tensorBy (vecTensor I J) L M ⊓ (LinearMap.ker (op A (J := J))).restrictScalars ℤ := by
  apply le_antisymm
  · apply le_inf
    · exact tensorBy_mono inf_le_left le_rfl
    · intro x hx
      change op A x = 0
      have h := apply_mem_of_mem_tensorBy ((op A).restrictScalars ℤ)
        (W := (⊥ : Submodule ℤ (E (I × J)))) (X := restrict A L) (Y := M) (t := vecTensor I J)
        (fun v hv w hw => by
          change op A (vecTensor I J v w) ∈ (⊥ : Submodule ℤ (E (I × J)))
          have h : highMap A v = 0 := hv.2
          rw [op_vecTensor,h,map_zero]
          simp) hx
      exact h
  · intro x hx
    obtain ⟨b,hb⟩ := exists_isBasis hM
    obtain ⟨v,hv,hx'⟩ := tensor_low_decompose hL hb hx.1
    have hh : ∑ j, vecTensor I J (highMap A (v j)) (b j) = 0 := by
      have h : op A x = 0 := hx.2
      rw [hx',map_sum] at h
      simpa only [op_vecTensor] using h
    have hzero (i : I) :
        ∑ j, (highMap A (v j) i) • b j = (0 : E J) := by
      apply WithLp.ofLp_injective 2
      funext k
      have h := congrArg (fun w : E (I × J) => w (i,k)) hh
      simpa only [vecTensor_apply,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply] using h
    have hker (j : _) : highMap A (v j) = 0 := by
      apply WithLp.ofLp_injective 2
      funext i
      exact Fintype.linearIndependent_iff.mp hb.indep (fun j => highMap A (v j) i) (hzero i) j
    rw [hx']
    exact Submodule.sum_mem _ fun j _ => mem_tensorBy ⟨hv j,hker j⟩ (hb.mem j)

end

variable [DecidableEq I]

theorem tensor_ambient_rows (M : Submodule ℤ (E J)) (x : E (I × J)) :
    x ∈ tensorBy (vecTensor I J) (integers (I := I)) M ↔ ∀ i, row x i ∈ M := by
  constructor
  · intro hx i
    let f : E (I × J) →ₗ[ℝ] E J :=
      { toFun := fun x => row x i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    change (f.restrictScalars ℤ) x ∈ M
    apply apply_mem_of_mem_tensorBy (f.restrictScalars ℤ) _ hx
    intro v hv w hw
    obtain ⟨z,rfl⟩ := (intCoord_mem v).mp hv
    have h : row (vecTensor I J (intCoord z) w) i = z i • w := by
      ext j
      change (z i : ℝ)*w j = _
      simp [zsmul_eq_mul]
    change row (vecTensor I J (intCoord z) w) i ∈ M
    rw [h]
    exact Submodule.smul_mem M _ hw
  · intro hx
    let e (i : I) : E I := intCoord (fun j => if i=j then 1 else 0)
    have he : (∑ i, vecTensor I J (e i) (row x i)) = x := by
      apply WithLp.ofLp_injective 2
      funext ⟨i,j⟩
      simp only [WithLp.ofLp_sum,Finset.sum_apply,vecTensor_apply,e,intCoord_apply,row_apply,
        Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul]
      simp
    rw [← he]
    exact Submodule.sum_mem _ fun i _ =>
      mem_tensorBy ((intCoord_mem _).mpr ⟨_,rfl⟩) (hx i)

end
end QL.TensorLift
