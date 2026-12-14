module

public import UnityRelations.CyclotomicLattice
public import QL.Lattice.Euclid.Tensor

@[expose] public section

/-! The sum-zero projection in every low prime direction. Its image of
the ambient integers is the dual of the saturated sum-zero lattice. -/
namespace Unity.CyclotomicProjected

open Finset Matrix Submodule CyclotomicBox CyclotomicLattice MatrixDiscriminant AxisDiagonal
open QL QL.Euclid QL.CoordinateProjector QL.CoordinateReduction
open scoped BigOperators Classical InnerProductSpace Pointwise
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] (n : P → ℕ)

def denom : ℝ := ∏ p, ((n p+1:ℕ):ℝ)

omit [DecidableEq P] in
theorem denom_pos : 0 < denom n := by unfold denom; positivity

def projection : V n →ₗ[ℝ] V n := (denom n)⁻¹ • projLinear n

def space : Submodule ℝ (V n) := LinearMap.range (projection n)

def integersOn : Submodule ℤ (V n) := integers ⊓ (space n).restrictScalars ℤ

def lattice : Submodule ℤ (V n) := linearImage (space n).starProjection.toLinearMap integers

theorem square_whole : whole n * whole n = denom n • whole n := by
  let B : Matrix (I n) (I n) ℝ := tensor (fun p => basis (n p))
  let C : Matrix (I n) (I n) ℝ := tensor (fun p => invBasis (n p))
  let w (b : I n) := if BooleanModRank.active n b = univ then denom n else 0
  let D := diagonal w
  have hCB : C*B=1 := BooleanProjector.inv_eigen n (fun _ => by positivity)
  have hBC : B*C=1 := mul_eq_one_comm.mp hCB
  have hAB : whole n * B = B * D := by
    unfold whole
    simpa only [B,D,w,denom,mem_univ,decide_true] using
      (BooleanModRank.projector_diag (K := ℝ) n (univ : Finset P))
  have hDD : D*D=denom n • D := by
    rw [show D = diagonal w from rfl,diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hb : BooleanModRank.active n i = univ <;> simp [Matrix.smul_apply,smul_eq_mul,hb,w]
    · simp [Matrix.smul_apply,h]
  have hA : (whole n * whole n)*B = (denom n • whole n)*B := by
    rw [mul_assoc,hAB,← mul_assoc,hAB,mul_assoc,hDD,mul_smul_comm,smul_mul_assoc,hAB]
  have H := congrArg (· * C) hA
  simpa only [mul_assoc,hBC,mul_one] using H

omit [DecidableEq P] in
theorem transpose_whole : (whole n)ᵀ = whole n := by
  ext x y
  simp [whole_apply,eq_comm]

theorem proj_mul (v : V n) :
    projLinear n (projLinear n v) = denom n • projLinear n v := by
  apply WithLp.ofLp_injective 2
  change (whole n *ᵥ (whole n *ᵥ v.ofLp)) = (denom n) • (whole n *ᵥ v.ofLp)
  rw [mulVec_mulVec,square_whole,smul_mulVec]

theorem proj_symm (u v : V n) :
    ⟪projLinear n u,v⟫_ℝ = ⟪u,projLinear n v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change v.ofLp ⬝ᵥ (whole n *ᵥ u.ofLp) = (whole n *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [dotProduct_comm (whole n *ᵥ v.ofLp) u.ofLp]
  simpa only [transpose_whole] using dotProduct_transpose_mulVec (whole n) v.ofLp u.ofLp

theorem projector_symm : (projection n).IsSymmetricProjection := by
  refine ⟨?_,?_⟩
  · change projection n * projection n = projection n
    apply LinearMap.ext
    intro v
    change ((denom n)⁻¹ • projLinear n) (((denom n)⁻¹ • projLinear n) v) = _
    simp only [LinearMap.smul_apply,map_smul,proj_mul,smul_smul]
    rw [inv_mul_cancel₀ (denom_pos n).ne',mul_one]
    rfl
  · intro u v
    simp only [projection,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,proj_symm]

theorem projection_eq : projection n = (space n).starProjection.toLinearMap :=
  (LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp (projector_symm n)).choose_spec

theorem integersOn_sat : IsSaturated (integersOn n) (integers (I := I n)) :=
  ⟨inf_le_left,fun _ hv hs => ⟨hv,(span_le.mpr (fun _ h => h.2) : linearSpan (integersOn n) ≤ space n) hs⟩⟩

theorem projection_coordinate (x : V n) (i : I n) :
    (projection n x) i = (denom n)⁻¹ * (whole n *ᵥ x.ofLp) i := rfl

theorem project_mul_standard (z : I n → ℤ) :
    projLinear n (intCoord z) ∈ integersOn n := by
  have hmat : (BoundaryMatrix.intBlock n ({univ} : Finset (Finset P))).map
      (Int.castRingHom ℝ) = whole n := by
    rw [BoundaryMatrix.map_intBlock,BooleanProjector.BlockSum,sum_singleton]
    simp [whole]
  have hq : projLinear n (intCoord z) = intCoord (BoundaryMatrix.intBlock n {univ} *ᵥ z) := by
    apply WithLp.ofLp_injective 2
    funext i
    change (whole n *ᵥ fun j => (z j : ℝ)) i = ((BoundaryMatrix.intBlock n {univ} *ᵥ z) i : ℝ)
    rw [← hmat]
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Int.cast_sum,Int.cast_mul]
    rfl
  refine ⟨hq ▸ (intCoord_mem _).mpr ⟨_,rfl⟩,?_⟩
  change projLinear n (intCoord z) ∈ LinearMap.range (projection n)
  use denom n • intCoord z
  simp only [projection,LinearMap.smul_apply,map_smul,smul_smul,mul_inv_cancel₀ (denom_pos n).ne',one_smul]

theorem span_integersOn : linearSpan (integersOn n) = space n := by
  refine le_antisymm (span_le.mpr (fun x hx => hx.2)) ?_
  intro x hx
  obtain ⟨y,rfl⟩ := hx
  have he : projection n y ∈ linearSpan (integersOn n) := by
    have hy := coordBasis.sum_repr y
    rw [← hy,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    have hi : coordBasis i = intCoord (fun j => if i = j then 1 else 0) := by
      apply WithLp.ofLp_injective 2
      funext j
      change EuclideanSpace.basisFun (I n) ℝ i j = _
      rw [EuclideanSpace.basisFun_apply,PiLp.single_apply]
      by_cases h : i = j <;> simp [intCoord,h,eq_comm]
    rw [hi]
    exact Submodule.smul_mem _ _ (subset_span (project_mul_standard n _))
  exact he

theorem lattice_eq_dual : lattice n = dual (integersOn n) := by
  rw [dual_eq_projected (integersOn_sat n),span_integersOn,lattice]

theorem lattice_discrete : IsDiscreteLattice (lattice n) := by
  rw [lattice_eq_dual]
  exact (integers_lat.mono (integersOn_sat n).le).isLat_dual

theorem block_eq : denom n • mat (space n) = BooleanProjector.BlockSum n {univ} := by
  have hh : (BooleanProjector.BlockSum n {univ} : Matrix _ _ ℝ) = whole n := by
    simp [BooleanProjector.BlockSum,whole]
  rw [hh]
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,mat_apply]
  have h := congrArg (fun z : V n => z i)
    (LinearMap.congr_fun (projection_eq n) (coordBasis j))
  change (projection n (coordBasis j)) i = ((space n).starProjection (coordBasis j)) i at h
  rw [← h,projection_coordinate,mul_inv_cancel_left₀ (denom_pos n).ne']
  have he : (coordBasis j : V n).ofLp = fun i => if i=j then 1 else 0 := by
    funext i
    change EuclideanSpace.basisFun (I n) ℝ j i = _
    simp [EuclideanSpace.basisFun_apply,PiLp.single_apply]
  rw [he]
  simp [Matrix.mulVec,dotProduct,mul_ite]


theorem local_full (p : P) : localRank n p {univ} = ∏ q : BoundaryMatrix.Away p, n q := by
  have hx (T : Finset (BoundaryMatrix.Away p)) : BoundaryMatrix.lift p T ≠ univ := by
    intro h
    have hn : p ∉ BoundaryMatrix.lift p T := by simp [BoundaryMatrix.lift]
    rw [h] at hn
    exact hn (mem_univ _)
  have he (T : Finset (BoundaryMatrix.Away p)) : insert p (BoundaryMatrix.lift p T) = univ ↔ T = univ := by
    constructor
    · intro h
      ext q
      have hq : q.val ∈ insert p (BoundaryMatrix.lift p T) := by rw [h]; exact mem_univ _
      simpa [q.property,BoundaryMatrix.mem_lift] using hq
    · intro h
      subst T
      apply eq_univ_of_forall
      intro q
      by_cases hq : q=p
      · simp [hq]
      · have H := (BoundaryMatrix.mem_lift p univ ⟨q,hq⟩).mpr (mem_univ _)
        exact mem_insert_of_mem H
  unfold localRank
  rw [sum_filter]
  have hf (T : Finset (BoundaryMatrix.Away p)) : (False ≠ (T = univ)) ↔ T = univ := by tauto
  simp only [mem_singleton,hx,he,hf]
  simp

theorem full_rank : latticeRank (lattice n) = ∏ p, n p := by
  have hlat := integers_lat.mono (integersOn_sat n).le
  have hmat := block_eq n
  rw [← span_integersOn n] at hmat
  rw [lattice_eq_dual,hlat.rk_dual,rank_for_blocks n hlat {univ} hmat,weightRank,sum_singleton]

theorem log_covol (hp : ∀ p, (n p+1).Prime) (hco : ∀ p q, p ≠ q → (n p+1).Coprime (n q+1)) :
    Real.log (covolume (lattice n)) =
      -(latticeRank (lattice n):ℝ)/2 * ∑ p, Real.log (n p+1:ℕ)/(n p:ℝ) := by
  have hlat := integers_lat.mono (integersOn_sat n).le
  have hmat := block_eq n
  rw [← span_integersOn n] at hmat
  have h := covol_discriminant_for_blocks n (integersOn_sat n) hp hco {univ} hmat
  have hn (p : P) : (0:ℝ) < n p := by exact_mod_cast (show 0<n p from by have := (hp p).two_le; omega)
  rw [lattice_eq_dual,eq_inv_of_mul_eq_one_left hlat.covol_dual,Real.log_inv,← lattice_eq_dual,
    full_rank,Nat.cast_prod,mul_sum]
  have hsplit (p : P) : (((∏ q : BoundaryMatrix.Away p, n q) : ℕ) : ℝ) =
      (∏ q, (n q:ℝ))/(n p:ℝ) := by
    rw [Nat.cast_prod,← mul_prod_erase univ _ (mem_univ p)]
    have HH := Finset.prod_subtype (F := (inferInstance : Fintype (BoundaryMatrix.Away p)))
      ((univ : Finset P).erase p) (by intro; simp) (fun q => (n q:ℝ))
    rw [HH,mul_div_cancel_left₀ _ (hn p).ne']
  simp_rw [local_full,hsplit] at h
  have hh (p : P) : -(∏ q, (n q:ℝ))/2 * (Real.log (n p+1:ℕ)/(n p:ℝ)) =
      -(Real.log (n p+1:ℕ) * ((∏ q, (n q:ℝ))/(n p:ℝ))) / 2 := by ring
  simp_rw [hh]
  rw [← sum_div,sum_neg_distrib]
  linarith

theorem low_covol :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Finset ℕ) (B : ℕ), 2 ≤ B →
      (∀ p ∈ H, p.Prime ∧ p ≤ B) →
      (Real.exp (-(Real.log B+C)/2)) ^ latticeRank (lattice (BoundaryTransport.n H)) ≤
        covolume (lattice (BoundaryTransport.n H)) := by
  obtain ⟨C,hC,hM⟩ := ColourMertens.log_prime_weight_bound
  refine ⟨C,hC,?_⟩
  intro H B hB hH
  let n := BoundaryTransport.n H
  have hp (p : BoundaryTransport.P H) : n p+1 = p.val :=
    Nat.sub_add_cancel (hH _ p.property).1.one_lt.le
  have hco (p q : BoundaryTransport.P H) (h : p ≠ q) : (n p+1).Coprime (n q+1) := by
    rw [hp p,hp q]
    exact (hH _ p.property).1.coprime_iff_not_dvd.mpr
      fun hx => h (Subtype.ext (((hH _ q.property).1.eq_one_or_self_of_dvd _ hx).resolve_left
        (hH _ p.property).1.ne_one))
  have h := log_covol n (fun p => hp p ▸ (hH _ p.property).1) hco
  have hh : (∑ p, Real.log (n p+1:ℕ)/(n p:ℝ)) = ∑ p ∈ H, Real.log (p:ℝ)/((p:ℝ)-1) := by
    rw [← Finset.sum_coe_sort H]
    apply sum_congr rfl
    intro p _
    rw [hp]
    change _ / ((p.val-1:ℕ):ℝ) = _
    rw [Nat.cast_sub (hH _ p.property).1.one_lt.le,Nat.cast_one]
  have hs : (∑ p ∈ H, Real.log (p:ℝ)/((p:ℝ)-1)) ≤ Real.log B+C := by
    refine (sum_le_sum_of_subset_of_nonneg (t := Boundary.primesTo B)
      (fun p hp => Boundary.mem_primesTo.mpr ⟨(hH p hp).2,(hH p hp).1⟩) ?_).trans ?_
    · intro p hp _
      have H : (2:ℝ) ≤ p := by exact_mod_cast (Boundary.mem_primesTo.mp hp).2.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    · linarith only [(abs_le.mp (hM B hB)).2]
  rw [hh] at h
  apply (Real.log_le_log_iff (by positivity) (lattice_discrete n).covol_pos).mp
  rw [Real.log_pow,Real.log_exp,h]
  nlinarith only [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ latticeRank (lattice n) by positivity)]

end
end Unity.CyclotomicProjected
