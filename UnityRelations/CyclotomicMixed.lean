module

public import UnityRelations.CyclotomicProjected
public import UnityRelations.CyclotomicCommutant
public import LrrCompat.TensorLift

@[expose] public section

/-! Mixed covolume estimate for the high-prime relation lattice tensored
with the projected low-prime integer lattice. A minimizing saturated
submodule is low-digit invariant and hence splits along the entire low
sum-zero factor. -/
namespace Unity.CyclotomicMixed

open Matrix Submodule Finset CyclotomicLattice
open QL QL.Euclid QL.CoordinateProjector QL.CoordinateReduction QL.TensorLift
open scoped BigOperators Classical Pointwise
noncomputable section

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (n : P → ℕ) (m : Q → ℕ)

abbrev T := E (I n × I m)
abbrev G := relationLattice n
abbrev M := CyclotomicProjected.lattice m

def mixed : Submodule ℤ (T n m) := tensorBy (vecTensor (I n) (I m)) (G n) (M m)

theorem discrete : IsDiscreteLattice (mixed n m) :=
  isTensor_vecTensor.isLat_tensorBy (integers_lat.mono (lattice_saturated n).le)
    (CyclotomicProjected.lattice_discrete m)

theorem project_fixed {x : V m} (hx : x ∈ CyclotomicProjected.space m) :
    CyclotomicProjected.projection m x = x := by
  rw [CyclotomicProjected.projection_eq]
  exact (CyclotomicProjected.space m).starProjection_eq_self_iff.mpr hx

theorem projection_comm (σ : ∀ q, Equiv.Perm (Fin (m q+1))) (x : V m) :
    CyclotomicProjected.projection m (permutation (eig m σ) x) =
      permutation (eig m σ) (CyclotomicProjected.projection m x) := by
  simp only [CyclotomicProjected.projection,LinearMap.smul_apply,permutation_proj,map_smul]

theorem integers_perm (e : Equiv.Perm (I m)) {x : V m} (hx : x ∈ integers) :
    permutation e x ∈ integers := by
  obtain ⟨z,rfl⟩ := (intCoord_mem x).mp hx
  refine (intCoord_mem _).mpr ⟨fun i => z (e.symm i),?_⟩
  apply WithLp.ofLp_injective 2
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  change (z (e.symm (e j)) : ℝ) = permutation e (intCoord z) (e j)
  rw [Equiv.symm_apply_apply,permutation_coords,intCoord_apply]

theorem low_perm (σ : ∀ q, Equiv.Perm (Fin (m q+1))) {x : V m} (hx : x ∈ M m) :
    permutation (eig m σ) x ∈ M m := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨permutation (eig m σ) y,integers_perm m _ hy,?_⟩
  rw [← CyclotomicProjected.projection_eq]
  exact projection_comm m σ y

def lowEquiv (σ : ∀ q, Equiv.Perm (Fin (m q+1))) : Equiv.Perm (I n × I m) :=
  Equiv.prodCongr (Equiv.refl _) (eig m σ)

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem lowEquiv_apply (σ : ∀ q, Equiv.Perm (Fin (m q+1))) (i : I n) (j : I m) :
    lowEquiv n m σ (i,j) = (i,eig m σ j) := rfl

theorem tensor_perm (σ : ∀ q, Equiv.Perm (Fin (m q+1))) (v : V n) (w : V m) :
    permutation (lowEquiv n m σ) (vecTensor (I n) (I m) v w) =
      vecTensor (I n) (I m) v (permutation (eig m σ) w) := by
  apply WithLp.ofLp_injective 2
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (lowEquiv n m σ).surjective k
  change (permutation (lowEquiv n m σ) (vecTensor (I n) (I m) v w))
      (lowEquiv n m σ (i,j)) = _
  rw [permutation_coords]
  change v i * w j = v i * permutation (eig m σ) w (eig m σ j)
  rw [permutation_coords]

theorem mixed_perm (σ : ∀ q, Equiv.Perm (Fin (m q+1))) :
    linearImage (permutation (lowEquiv n m σ)).toLinearEquiv.toLinearMap (mixed n m) =
      mixed n m := by
  have fw (σ : ∀ q, Equiv.Perm (Fin (m q+1))) {x : T n m} (hx : x ∈ mixed n m) :
      permutation (lowEquiv n m σ) x ∈ mixed n m := by
    apply apply_mem_of_mem_tensorBy
      ((permutation (lowEquiv n m σ)).toLinearEquiv.toLinearMap.restrictScalars ℤ) _ hx
    intro v hv w hw
    change permutation (lowEquiv n m σ) (vecTensor (I n) (I m) v w) ∈ mixed n m
    rw [tensor_perm]
    exact mem_tensorBy hv (low_perm m σ hw)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact fw σ hy
  · intro hx
    let σ' (q : Q) := (σ q).symm
    have he : lowEquiv n m σ' = (lowEquiv n m σ).symm := rfl
    refine ⟨permutation (lowEquiv n m σ') x,fw σ' hx,?_⟩
    rw [he]
    apply WithLp.ofLp_injective 2
    funext i
    obtain ⟨j,rfl⟩ := (lowEquiv n m σ).surjective i
    change permutation (lowEquiv n m σ) (permutation (lowEquiv n m σ).symm x)
      (lowEquiv n m σ j) = _
    rw [permutation_coords,← Equiv.symm_apply_apply (lowEquiv n m σ) j,permutation_coords]
    simp only [Equiv.apply_symm_apply]

def rowMap (i : I n) : T n m →ₗ[ℝ] V m :=
  { toFun := fun x => row x i
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem row_in_low {x : T n m} (hx : x ∈ mixed n m) (i : I n) : row x i ∈ M m :=
  (tensor_ambient_rows (M m) x).mp
    (tensorBy_mono (lattice_saturated n).le le_rfl hx) i

theorem low_projection_int {x : V m} (hx : x ∈ M m) :
    CyclotomicProjected.denom m • x ∈ integers := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := (intCoord_mem y).mp hy
  rw [← CyclotomicProjected.projection_eq]
  change CyclotomicProjected.denom m • (CyclotomicProjected.projection m (intCoord z)) ∈ _
  simp only [CyclotomicProjected.projection,LinearMap.smul_apply,smul_smul,
    mul_inv_cancel₀ (CyclotomicProjected.denom_pos m).ne',one_smul]
  exact (CyclotomicProjected.project_mul_standard m z).1

theorem coarse_floor {W : Submodule ℤ (T n m)} (hW : W ≤ mixed n m) :
    ((CyclotomicProjected.denom m)⁻¹) ^ latticeRank W ≤ covolume W := by
  let N := CyclotomicProjected.denom m
  have hN := CyclotomicProjected.denom_pos m
  have hgrid : N • W ≤ integers := by
    rw [smul_eq_linearImage]
    rintro _ ⟨x,hx,rfl⟩
    let z (ij : I n × I m) : ℤ := Classical.choose
      ((intCoord_mem _).mp (low_projection_int m (row_in_low n m (hW hx) ij.1))) ij.2
    apply (intCoord_mem _).mpr
    use z
    apply WithLp.ofLp_injective 2
    funext ij
    have h := Classical.choose_spec
      ((intCoord_mem _).mp (low_projection_int m (row_in_low n m (hW hx) ij.1)))
    exact congrArg (fun v : V m => v ij.2) h
  have hd := CovolReduction.covol_ge_one integers_lat integers_dual hgrid
  rw [((discrete n m).mono hW).covol_smul hN] at hd
  rw [inv_pow,inv_eq_one_div,div_le_iff₀ (pow_pos hN _)]
  simpa only [mul_comm] using hd

theorem space_rows {W : Submodule ℤ (T n m)} (hle : W ≤ mixed n m)
    {x : T n m} (hx : x ∈ linearSpan W) (i : I n) :
    row x i ∈ CyclotomicProjected.space m := by
  have h : linearSpan W ≤ (CyclotomicProjected.space m).comap (rowMap n m i) := by
    apply span_le.mpr
    intro y hy
    obtain ⟨z,hz,he⟩ := row_in_low n m (hle hy) i
    change row y i ∈ CyclotomicProjected.space m
    rw [← he]
    exact (CyclotomicProjected.space m).starProjection_apply_mem z
  exact h hx

theorem split_invariant (hm : ∀ q, 0 < m q) (W : Sat (mixed n m))
    (hinv : ∀ σ, linearImage (permutation (lowEquiv n m σ)).toLinearEquiv.toLinearMap W.1 = W.1) :
    ∃ L ≤ G n, W.1 = tensorBy (vecTensor (I n) (I m)) L (M m) := by
  let S := linearSpan W.1
  let B (i k : I n) : Matrix (I m) (I m) ℝ := fun j l => mat S (i,j) (k,l)
  let N := CyclotomicProjected.denom m
  have hN := CyclotomicProjected.denom_pos m
  have blocks (i k : I n) : ∃ u : ℝ, B i k = u • whole m := by
    apply CyclotomicCommutant.scalar_on_top_left m hm (fun _ => by positivity)
    · intro σ j l
      have hh := congrArg (fun L : Submodule ℤ (T n m) => linearSpan L) (hinv σ)
      rw [linearSpan_linearImage] at hh
      exact mat_equivariant S (lowEquiv n m σ) hh (i,j) (k,l)
    · ext j l
      have hr := space_rows n m W.2.le (S.starProjection_apply_mem (coordBasis (k,l))) i
      have h := congrArg (fun x : V m => x j) (project_fixed m hr)
      rw [CyclotomicProjected.projection_coordinate] at h
      have h' := congrArg (N * ·) h
      rw [← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul] at h'
      change (∑ t, whole m j t * B i k t l) = N * B i k j l
      change (∑ t, whole m j t * (S.starProjection (coordBasis (k,l))) (i,t)) =
        N * (S.starProjection (coordBasis (k,l))) (i,j) at h'
      simpa only [B,mat_apply] using h'
  choose s hs using blocks
  let F : Matrix (I n) (I n) ℝ := fun i k => s i k * N
  have hQ (x : T n m) (hx : x ∈ mixed n m) : S.starProjection x = TensorLift.op F x := by
    apply WithLp.ofLp_injective 2
    funext ⟨i,j⟩
    change (S.starProjection x) (i,j) = TensorLift.op F x (i,j)
    rw [← mat_mulVec,op_apply]
    change (∑ k : I n × I m, mat S (i,j) k * x k) = _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    change ∑ l, B i k j l * x (k,l) = _
    rw [hs]
    have h := congrArg (fun y : V m => y j)
      (project_fixed m (space_rows n m le_rfl (subset_span hx) k))
    rw [CyclotomicProjected.projection_coordinate] at h
    have h' := congrArg (N * ·) h
    rw [← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul] at h'
    change (∑ l, whole m j l * x (k,l)) = N * x (k,j) at h'
    simp only [F,Matrix.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,h']
  have hK (x : T n m) :
      TensorLift.op (F-1) x = 0 ↔ TensorLift.op F x = x := by
    have hh : TensorLift.op (F-1) x = TensorLift.op F x-x := by
      apply WithLp.ofLp_injective 2
      funext ⟨i,j⟩
      change (∑ k, (F i k - (1 : Matrix (I n) (I n) ℝ) i k)*x (k,j)) =
        (∑ k, F i k * x (k,j))-x (i,j)
      simp [sub_mul,sum_sub_distrib,Matrix.one_apply,ite_mul]
    rw [hh,sub_eq_zero]
  refine ⟨restrict (F-1) (G n),inf_le_left,?_⟩
  rw [tensor_restrict _ _ (integers_lat.mono (lattice_saturated n).le)
    (CyclotomicProjected.lattice_discrete m)]
  ext x
  show x ∈ W.1 ↔ x ∈ mixed n m ∧ TensorLift.op (F-1) x = 0
  constructor
  · intro hx
    have hh := W.2.le hx
    refine ⟨hh,(hK x).mpr ?_⟩
    rw [← hQ x hh]
    exact S.starProjection_eq_self_iff.mpr (subset_span hx)
  · rintro ⟨hx,h⟩
    apply W.2.mem x hx
    exact S.starProjection_eq_self_iff.mp ((hQ x hx).trans ((hK x).mp h))

theorem mixed_covol_of_factors (hm : ∀ q, 0 < m q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hhi : ∀ L ≤ G n, a ^ latticeRank L ≤ covolume L)
    (hlo : b ^ latticeRank (M m) ≤ covolume (M m)) :
    ∀ L ≤ mixed n m, (a*b) ^ latticeRank L ≤ covolume L := by
  by_contra! hh
  obtain ⟨W,hbad,hinv⟩ := CovolReduction.invariant_bad (discrete n m) (mul_pos ha hb)
    (inv_pos.mpr (CyclotomicProjected.denom_pos m)) (fun _ h => coarse_floor n m h) hh
  obtain ⟨L,hL,he⟩ := split_invariant n m hm W (fun σ =>
    hinv _ (mixed_perm n m σ) (fun x _ => (permutation _).norm_map x))
  have hLd := integers_lat.mono (hL.trans (lattice_saturated n).le)
  have hMd := CyclotomicProjected.lattice_discrete m
  rw [he,isTensor_vecTensor.rk_tensorBy hLd hMd,isTensor_vecTensor.covol_tensorBy hLd hMd] at hbad
  apply hbad.not_ge
  have h₁ := pow_le_pow_left₀ (by positivity) (hhi L hL) (latticeRank (M m))
  have h₂ := pow_le_pow_left₀ (by positivity) hlo (latticeRank L)
  rw [← pow_mul] at h₁ h₂
  rw [Nat.mul_comm (latticeRank (M m)) (latticeRank L)] at h₂
  rw [mul_pow]
  exact mul_le_mul h₁ h₂ (by positivity) (pow_nonneg hLd.covol_pos.le _)

end
end Unity.CyclotomicMixed
