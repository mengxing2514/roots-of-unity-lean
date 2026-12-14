module

public import LrrCompat.CoordinateProjector
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public section

/-! Reduction of the ambient integral coordinates, and equality of the
projection/CRT images. We need no global surjectivity of the quotient. -/
namespace QL.CoordinateReduction

open Euclid Matrix Submodule CoordinateProjector
open scoped Classical Pointwise BigOperators
noncomputable section

variable {I P : Type}

def intCoord (z : I → ℤ) : E I := WithLp.toLp 2 (fun i => (z i : ℝ))

theorem intCoord_apply (z : I → ℤ) (i : I) : intCoord z i = (z i : ℝ) := rfl

variable [Fintype I] [Fintype P] [DecidableEq I]

theorem intCoord_mem (x : E I) : x ∈ integers ↔ ∃ z : I → ℤ, intCoord z = x := by
  rw [integers,mem_spannedLattice]
  refine exists_congr (fun z => ?_)
  have h : (∑ i, (z i : ℝ) • coordBasis i) = intCoord z := by
    ext j
    have hk (i : I) : (coordBasis i : E I) j = if i = j then 1 else 0 := by
      change EuclideanSpace.basisFun I ℝ i j = _
      rw [EuclideanSpace.basisFun_apply,PiLp.single_apply]
      simp [eq_comm]
    simp [hk,intCoord]
  rw [h]

def intCoordEquiv : (I → ℤ) ≃ₗ[ℤ] (integers (I := I)) := by
  let f : (I → ℤ) →ₗ[ℤ] (integers (I := I)) :=
    { toFun := fun z => ⟨intCoord z,(intCoord_mem _).mpr ⟨z,rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        ext i
        simp [intCoord_apply,Int.cast_add]
      map_smul' := by
        intro m x
        apply Subtype.ext
        ext i
        simp [intCoord_apply,zsmul_eq_mul] }
  have hinj : Function.Injective f := by
    intro x y he
    funext i
    have hh : (x i : ℝ) = (y i : ℝ) := congrArg (fun v : integers => (v : E I) i) he
    exact_mod_cast hh
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := (intCoord_mem _).mp x.property
    exact ⟨z,Subtype.ext hz⟩
  exact LinearEquiv.ofBijective f ⟨hinj,hsurj⟩

theorem intCoordEquiv_apply (z : I → ℤ) : ((intCoordEquiv z : integers) : E I) = intCoord z := rfl

theorem intCoordEquiv_symm_apply (x : integers (I := I)) (i : I) :
    (intCoordEquiv.symm x i : ℝ) = (x : E I) i := by
  exact congrArg (fun v : integers => (v : E I) i) (intCoordEquiv.apply_symm_apply x)

variable (a : P → ℕ) (hco : Pairwise fun p q => (a p).Coprime (a q))

def residues (x : integers (I := I)) : ∀ p, I → ZMod (a p) :=
  fun p i => (intCoordEquiv.symm x i : ZMod (a p))

include hco in
theorem residues_eq_iff (x y : integers (I := I)) :
    residues a x = residues a y ↔ x - y ∈ LinearMap.range
      (LinearMap.lsmul ℤ (integers (I := I)) ((∏ p, a p : ℕ) : ℤ)) := by
  let e := ZMod.prodEquivPi a hco
  have h (z : ℤ) (p : P) : (e (z : ZMod (∏ p, a p))) p = (z : ZMod (a p)) :=
    map_intCast ((Pi.evalRingHom (fun p => ZMod (a p)) p).comp e.toRingHom) z
  have he (z w : ℤ) : (∀ p, (z : ZMod (a p)) = (w : ZMod (a p))) ↔
      ((∏ p, a p : ℕ) : ℤ) ∣ z - w := by
    have H : (∀ p, (z : ZMod (a p)) = (w : ZMod (a p))) ↔
        (z : ZMod (∏ p, a p)) = (w : ZMod (∏ p, a p)) := by
      simp_rw [← h]
      exact ⟨fun hh => e.injective (funext hh), fun hh p => congrFun (congrArg e hh) p⟩
    rw [H,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  constructor
  · intro hres
    have hpos (i : I) := (he _ _).mp (fun p => congrFun (congrFun hres p) i)
    choose z hz using hpos
    use intCoordEquiv z
    apply intCoordEquiv.symm.injective
    funext i
    have hh := (intCoordEquiv.symm.map_smul ((∏ p, a p : ℕ) : ℤ) (intCoordEquiv z))
    change intCoordEquiv.symm (((∏ p, a p : ℕ) : ℤ) • intCoordEquiv z) i = _
    rw [hh,intCoordEquiv.symm_apply_apply,map_sub]
    exact (hz i).symm
  · rintro ⟨z,hz⟩
    funext p i
    apply ((he _ _).mpr ?_) p
    use intCoordEquiv.symm z i
    have hh := congrArg (fun w => intCoordEquiv.symm w i) hz
    simpa only [LinearMap.lsmul_apply,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] using hh.symm


abbrev Z := integers (I := I)
def N := ∏ p, a p
def multiples : Submodule ℤ (Z (I := I)) :=
  LinearMap.range (LinearMap.lsmul ℤ (Z (I := I)) (N a : ℤ))

include hco in
def quotientRead : (Z (I := I) ⧸ multiples (I := I) a) → (∀ p, I → ZMod (a p)) :=
  Quotient.lift (residues a) fun x y h =>
    (residues_eq_iff a hco x y).mpr ((Submodule.quotientRel_def (p := multiples a)).mp h)

include hco in
theorem quotientRead_injective : Function.Injective (quotientRead (I := I) a hco) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro x y h
  apply Quotient.sound
  exact (Submodule.quotientRel_def (p := multiples a)).mpr ((residues_eq_iff a hco x y).mp h)

def reductionRead (M : Matrix I I ℤ) (z : I → ℤ) : ∀ p, I → ZMod (a p) :=
  fun p => (M.map (Int.castRingHom (ZMod (a p)))) *ᵥ (fun i => (z i : ZMod (a p)))

omit [Fintype P] in
theorem residues_matrix (M : Matrix I I ℤ) (Z : I → ℤ) :
    residues a (intCoordEquiv (M *ᵥ Z)) = reductionRead a M Z := by
  funext p i
  simp only [residues,intCoordEquiv.symm_apply_apply,reductionRead,Matrix.mulVec,dotProduct,
    Matrix.map_apply,Int.cast_sum,Int.cast_mul]
  rfl

theorem nsmul_proj_eq (W : Submodule ℝ (E I)) (M : Matrix I I ℤ)
    (h : (N a : ℝ) • mat W = M.map (Int.castRingHom ℝ)) (z : I → ℤ) :
    N a • W.starProjection (intCoord z) = intCoord (M *ᵥ z) := by
  apply WithLp.ofLp_injective 2
  funext i
  have hh := congrArg (fun A : Matrix I I ℝ => (A *ᵥ (fun j => (z j : ℝ))) i) h
  simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul] at hh
  have hrs : ((M.map (Int.castRingHom ℝ)) *ᵥ fun j => (z j : ℝ)) i = ((M *ᵥ z) i : ℝ) := by
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Int.cast_sum,Int.cast_mul]
    rfl
  rw [hrs] at hh
  have he := mat_mulVec W (intCoord z) i
  simp only [intCoord_apply] at he ⊢
  rw [he] at hh
  change (N a • W.starProjection (intCoord z)) i = _
  simpa [Nat.cast_smul_eq_nsmul] using hh

include hco in
theorem covol_sq_eq_matrix_image {T : Submodule ℤ (E I)}
    (hT : IsSaturated T (integers (I := I))) (hpos : 0 < N a) (M : Matrix I I ℤ)
    (hmat : (N a : ℝ) • mat (linearSpan T) = M.map (Int.castRingHom ℝ)) :
    covolume T ^ 2 = (Nat.card (Set.range (reductionRead a M)) : ℝ) := by
  have hD : ∀ x ∈ dual T, N a • x ∈ integers := by
    intro x hx
    rw [dual_eq_projected hT] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := (intCoord_mem y).mp hy
    change N a • (linearSpan T).starProjection (intCoord z) ∈ integers
    rw [nsmul_proj_eq a (linearSpan T) M hmat]
    exact (intCoord_mem _).mpr ⟨_,rfl⟩
  let R := CovolReduction.reduction (Z := integers) (M := T) (N a) hD
  have h := CovolReduction.covol_sq_eq_card_reduction integers_lat integers_dual hT _ hpos hD
  have hh (z : I → ℤ) : (linearSpan T).starProjection (intCoord z) ∈ dual T := by
    rw [dual_eq_projected hT]
    exact ⟨intCoord z, (intCoord_mem _).mpr ⟨z,rfl⟩, rfl⟩
  have hR (z : I → ℤ) : quotientRead a hco (R ⟨_,hh z⟩) = reductionRead a M z := by
    change residues a (⟨N a • (linearSpan T).starProjection (intCoord z),hD _ (hh z)⟩ : integers) = _
    have he : (⟨N a • (linearSpan T).starProjection (intCoord z),hD _ (hh z)⟩ : integers) =
        intCoordEquiv (M *ᵥ z) := Subtype.ext (nsmul_proj_eq a (linearSpan T) M hmat z)
    rw [he,residues_matrix]
  let f : LinearMap.range R → Set.range (reductionRead a M) := fun x =>
    ⟨quotientRead a hco x.1, by
      obtain ⟨v,hv⟩ := x.2
      have hw : (v : E I) ∈ dual T := v.property
      have hw := (congrArg (fun S : Submodule ℤ (E I) => (v : E I) ∈ S) (dual_eq_projected hT)).mp hw
      obtain ⟨y,hy,he⟩ := hw
      obtain ⟨z,rfl⟩ := (intCoord_mem y).mp hy
      have hz : v = ⟨_,hh z⟩ := Subtype.ext he.symm
      exact ⟨z,(hR z).symm.trans (congrArg (quotientRead a hco) ((congrArg R hz).symm.trans hv))⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (quotientRead_injective a hco (congrArg Subtype.val he))
    · rintro ⟨u,⟨z,rfl⟩⟩
      exact ⟨⟨R ⟨_,hh z⟩,⟨_,rfl⟩⟩,Subtype.ext (hR z)⟩
  rw [h]
  exact congrArg (fun k : ℕ => (k : ℝ)) (Nat.card_congr (Equiv.ofBijective f hf))

end
end QL.CoordinateReduction
