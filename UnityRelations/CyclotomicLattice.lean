module

public import UnityRelations.BoundaryTransport
public import UnityRelations.CyclotomicRank
public import UnityRelations.ColourMertens
public import LrrCompat.CoordinateReduction

@[expose] public section

/-! The discriminant of a saturated permutation-invariant digit lattice.
The only numerical input is the CRT cardinality of its dual quotient. -/
namespace Unity.CyclotomicLattice

open Finset Matrix CyclotomicBox MatrixDiscriminant AxisDiagonal
open QL QL.Euclid QL.CoordinateProjector QL.CoordinateReduction
open scoped BigOperators Classical Pointwise
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] (n : P → ℕ)

abbrev I := Digits n
abbrev V := E (I n)

def whole : Matrix (I n) (I n) ℝ := tensor (fun p => scaledProjector (n p) true)

def eig (σ : ∀ p, Equiv.Perm (Fin (n p+1))) : Equiv.Perm (I n) :=
  Equiv.piCongrRight σ

omit [Fintype P] [DecidableEq P] in
theorem eig_apply (σ : ∀ p, Equiv.Perm (Fin (n p+1))) (x : I n) :
    eig n σ x = BooleanProjector.permute n σ x := rfl

theorem mat_rank (W : Submodule ℝ (V n)) : (mat W).rank = Module.finrank ℝ W := by
  let e : V n ≃ₗ[ℝ] (I n → ℝ) := WithLp.linearEquiv 2 ℝ _
  have h : LinearMap.range (mat W).mulVecLin = W.map e.toLinearMap := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      let u := e.symm z
      refine ⟨W.starProjection u,W.starProjection_apply_mem _,?_⟩
      funext i
      change (W.starProjection u) i = (mat W *ᵥ z) i
      have he := mat_mulVec W u i
      exact he.symm
    · rintro ⟨x,hx,rfl⟩
      use e x
      funext i
      change (mat W *ᵥ fun j => x j) i = x i
      rw [mat_mulVec,W.starProjection_eq_self_iff.mpr hx]
  rw [Matrix.rank,h,e.finrank_map_eq]

theorem mat_invariant {T : Submodule ℤ (V n)}
    (hi : ∀ σ : ∀ p, Equiv.Perm (Fin (n p+1)),
      linearImage (permutation (eig n σ)).toLinearEquiv.toLinearMap T = T) :
    BooleanProjector.Invariant n (mat (linearSpan T)) := by
  intro σ i j
  have he := congrArg (fun T : Submodule ℤ (V n) => linearSpan T) (hi σ)
  rw [linearSpan_linearImage] at he
  exact mat_equivariant _ _ he _ _

def localRank (p : P) (F : Finset (Finset P)) : ℕ :=
  ∑ T ∈ (univ : Finset (BoundaryMatrix.Away p)).powerset.filter
    (fun T => (BoundaryMatrix.lift p T ∈ F) ≠ (insert p (BoundaryMatrix.lift p T) ∈ F)),
      ∏ q ∈ T, n q

def weightRank (F : Finset (Finset P)) : ℕ := ∑ T ∈ F, ∏ p ∈ T, n p

theorem covol_discriminant_for_blocks {T : Submodule ℤ (V n)}
    (hT : IsSaturated T (integers (I := I n)))
    (hp : ∀ p, (n p+1).Prime) (hco : ∀ p q, p ≠ q → (n p+1).Coprime (n q+1))
    (F : Finset (Finset P))
    (hmat : (∏ p, ((n p+1:ℕ):ℝ)) • mat (linearSpan T) = BooleanProjector.BlockSum n F) :
    2*Real.log (covolume T) = ∑ p, Real.log (n p+1:ℕ) * localRank n p F := by
  have hpos : 0 < CoordinateReduction.N (fun p => n p+1) := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have hMat' : (CoordinateReduction.N (fun p => n p+1) : ℝ) • mat (linearSpan T) =
      (BoundaryMatrix.intBlock n F).map (Int.castRingHom ℝ) := by
    rw [BoundaryMatrix.map_intBlock,CoordinateReduction.N,Nat.cast_prod,hmat]
  have hEq := covol_sq_eq_matrix_image (fun p => n p+1) hco hT hpos _ hMat'
  have hPos : 0 < covolume T := (integers_lat.mono hT.le).covol_pos
  change covolume T ^ 2 = (Nat.card (Set.range (MatrixDiscriminant.reduction
    (fun p => n p+1) (BoundaryMatrix.intBlock n F))) : ℝ) at hEq
  rw [MatrixDiscriminant.card_range_reduction _ _ hco hp] at hEq
  have hre (p : P) :
      (BoundaryMatrix.intBlock n F |>.map (Int.castRingHom (ZMod (n p+1)))).rank =
        localRank n p F := by
    let : Fact (Nat.Prime (n p+1)) := ⟨hp p⟩
    rw [BoundaryMatrix.map_intBlock]
    refine BoundaryMatrix.rank_mod_weighted n p F (ZMod.natCast_self _) ?_
    intro q
    have C := hco q p q.2
    intro he
    have Hd := (ZMod.natCast_eq_zero_iff (n q+1) (n p+1)).mp he
    have hh : n p+1 ∣ (n q+1).gcd (n p+1) := Nat.dvd_gcd Hd (dvd_refl _)
    rw [C.gcd_eq_one] at hh
    exact (hp p).not_dvd_one hh
  simp_rw [hre] at hEq
  have e := congrArg Real.log hEq
  rw [Real.log_pow,Nat.cast_prod,Real.log_prod] at e
  · simp_rw [Nat.cast_pow,Real.log_pow] at e
    simpa [mul_comm] using e
  · intro p _
    positivity

theorem rank_for_blocks {T : Submodule ℤ (V n)}
    (hT : IsDiscreteLattice T) (F : Finset (Finset P))
    (hmat : (∏ p, ((n p+1:ℕ):ℝ)) • mat (linearSpan T) = BooleanProjector.BlockSum n F) :
    latticeRank T = weightRank n F := by
  have hpos : (∏ p, ((n p+1:ℕ):ℝ)) ≠ 0 := by positivity
  rw [hT.rk_eq_finrank_linearSpan,← mat_rank n,
      ← Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hpos),
      hmat,BoundaryMatrix.rank_blocks n F (fun _ => by positivity),weightRank]

theorem projected_family {T : Submodule ℤ (V n)}
    (hT : IsSaturated T (integers (I := I n)))
    (hp : ∀ p, (n p+1).Prime) (hco : ∀ p q, p ≠ q → (n p+1).Coprime (n q+1))
    (hi : ∀ σ : ∀ p, Equiv.Perm (Fin (n p+1)),
      linearImage (permutation (eig n σ)).toLinearEquiv.toLinearMap T = T) :
    ∃ F : Finset (Finset P),
      (∏ p, ((n p+1:ℕ):ℝ)) • mat (linearSpan T) = BooleanProjector.BlockSum n F ∧
      latticeRank T = weightRank n F ∧
      2*Real.log (covolume T) = ∑ p, Real.log (n p+1:ℕ) * localRank n p F := by
  have hn (p : P) : 0 < n p := by have := (hp p).two_le; omega
  obtain ⟨F,_,hmat⟩ := BooleanProjector.from_invariance (K := ℝ) n hn
    (fun _ => by positivity) _ (mat_invariant n hi) (mat_idempotent _)
  exact ⟨F,hmat,rank_for_blocks n (integers_lat.mono hT.le) F hmat,
    covol_discriminant_for_blocks n hT hp hco F hmat⟩


def projLinear : V n →ₗ[ℝ] V n :=
  (WithLp.linearEquiv 2 ℝ (I n → ℝ)).symm.toLinearMap.comp
    ((whole n).mulVecLin.comp (WithLp.linearEquiv 2 ℝ (I n → ℝ)).toLinearMap)

def relationLattice : Submodule ℤ (V n) :=
  integers ⊓ (LinearMap.ker (projLinear n)).restrictScalars ℤ

omit [DecidableEq P] in
theorem whole_apply (x y : I n) :
    whole n x y = ∏ p, (((n p+1:ℕ):ℝ) * (if x p = y p then 1 else 0) - 1) := by
  simp [whole,tensor,scaledProjector,allOnes, Matrix.one_apply, smul_eq_mul]

private theorem whole_axis (l : ℕ) (x y : Fin (l+1)) :
    (scaledProjector l true : Matrix _ _ ℝ) x y =
      ∑ b : Fin l, (digitCoeff y b : ℝ) * (scaledProjector l true : Matrix _ _ ℝ) x b.succ := by
  refine Fin.cases ?_ (fun b => ?_) y
  · have H : (∑ y : Fin (l+1), (scaledProjector l true : Matrix _ _ ℝ) x y) = 0 := by
      simp [scaledProjector,allOnes,Matrix.one_apply,smul_eq_mul,mul_ite,sum_sub_distrib]
    rw [Fin.sum_univ_succ] at H
    simpa [digitCoeff,neg_mul,sum_neg_distrib] using eq_neg_of_add_eq_zero_left H
  · simp [digitCoeff,Fin.succ_inj]

theorem whole_column (x y : I n) :
    whole n x y = ∑ b : BasisDigits n, (coeff n y b : ℝ) * whole n x (short n b) := by
  unfold whole tensor
  let f (p : P) (b : Fin (n p)) : ℝ :=
    (digitCoeff (y p) b : ℝ) * scaledProjector (n p) true (x p) b.succ
  have he : (∑ b : BasisDigits n, (coeff n y b : ℝ) *
      ∏ p, scaledProjector (n p) true (x p) (short n b p)) =
      ∏ p, ∑ b, f p b := by
    rw [Fintype.prod_sum f]
    apply sum_congr rfl
    intro b _
    simp [f,coeff,short,← prod_mul_distrib]
  rw [he]
  apply prod_congr rfl
  intro p _
  exact whole_axis (n p) (x p) (y p)

theorem total_mem_lattice (hp : ∀ p, (n p+1).Prime)
    (hco : ∀ p q, p ≠ q → (n p+1).Coprime (n q+1))
    (c : I n → ℤ) (hc : PrimeCycle.total n c = 0) :
    intCoord c ∈ relationLattice n := by
  refine ⟨(intCoord_mem _).mpr ⟨c,rfl⟩,?_⟩
  change projLinear n (intCoord c) = 0
  apply WithLp.ofLp_injective 2
  funext x
  change ∑ y, whole n x y * (c y : ℝ) = 0
  rw [sum_congr rfl (fun y _ => congrArg (fun a : ℝ => a * (c y : ℝ)) (whole_column n x y))]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  have h := congrFun ((CyclotomicRank.total_eq_zero_iff n hp hco c).mp hc) b
  change canonical n c b = 0 at h
  have h' : (∑ y : I n, (c y : ℝ) * (coeff n y b : ℝ)) = 0 := by
    exact_mod_cast h
  have hh (y : I n) : (coeff n y b : ℝ) * whole n x (short n b) * (c y : ℝ) =
      ((c y : ℝ) * (coeff n y b : ℝ)) * whole n x (short n b) := by ring
  simp_rw [hh]
  rw [← sum_mul,h',zero_mul]

theorem lattice_saturated : IsSaturated (relationLattice n) (integers (I := I n)) := by
  refine ⟨inf_le_left,?_⟩
  intro x hx hh
  have h : linearSpan (relationLattice n) ≤ LinearMap.ker (projLinear n) := by
    apply Submodule.span_le.mpr
    exact fun y hy => hy.2
  exact ⟨hx,h hh⟩

omit [DecidableEq P] in
theorem permute_whole (σ : ∀ p, Equiv.Perm (Fin (n p+1))) (x y : I n) :
    whole n (eig n σ x) (eig n σ y) = whole n x y := by
  simp [whole_apply,eig]

theorem permutation_proj (σ : ∀ p, Equiv.Perm (Fin (n p+1))) (x : V n) :
    projLinear n (permutation (eig n σ) x) = permutation (eig n σ) (projLinear n x) := by
  apply WithLp.ofLp_injective 2
  funext i
  obtain ⟨j,rfl⟩ := (eig n σ).surjective i
  change (projLinear n (permutation (eig n σ) x)) (eig n σ j) = _
  rw [permutation_coords]
  change (∑ k, whole n (eig n σ j) k * (permutation (eig n σ) x) k) =
    ∑ k, whole n j k * x k
  conv_lhs => rw [← Equiv.sum_comp (eig n σ) (fun k => whole n (eig n σ j) k * (permutation (eig n σ) x) k)]
  simp only [permute_whole,permutation_coords]

theorem stable_relationLattice (σ : ∀ p, Equiv.Perm (Fin (n p+1))) :
    linearImage (permutation (eig n σ)).toLinearEquiv.toLinearMap (relationLattice n) =
      relationLattice n := by
  have hforw (σ : ∀ p, Equiv.Perm (Fin (n p+1))) {x : V n} (hx : x ∈ relationLattice n) :
      permutation (eig n σ) x ∈ relationLattice n := by
    have hk : projLinear n x = 0 := hx.2
    obtain ⟨z,rfl⟩ := (intCoord_mem x).mp hx.1
    refine ⟨(intCoord_mem _).mpr ⟨fun j => z ((eig n σ).symm j),?_⟩,?_⟩
    · apply WithLp.ofLp_injective 2
      funext i
      obtain ⟨j,rfl⟩ := (eig n σ).surjective i
      change (z ((eig n σ).symm (eig n σ j)) : ℝ) = (permutation (eig n σ) (intCoord z)) (eig n σ j)
      rw [Equiv.symm_apply_apply,permutation_coords,intCoord_apply]
    · change projLinear n (permutation (eig n σ) (intCoord z)) = 0
      rw [permutation_proj,hk,map_zero]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hforw σ hy
  · intro hx
    let σ' (p : P) := (σ p).symm
    have hh : eig n σ' = (eig n σ).symm := by ext i; rfl
    refine ⟨permutation (eig n σ') x,hforw σ' hx,?_⟩
    rw [hh]
    apply WithLp.ofLp_injective 2
    funext i
    obtain ⟨j,rfl⟩ := (eig n σ).surjective i
    change (permutation (eig n σ) (permutation (eig n σ).symm x)) (eig n σ j) = _
    rw [permutation_coords,← Equiv.symm_apply_apply (eig n σ) j,permutation_coords]
    simp only [Equiv.apply_symm_apply]


theorem full_not_in_family {T : Submodule ℤ (V n)} (hn : ∀ p, 0 < n p)
    (hle : T ≤ relationLattice n) (F : Finset (Finset P))
    (hmat : (∏ p, ((n p+1:ℕ):ℝ)) • mat (linearSpan T) = BooleanProjector.BlockSum n F) :
    univ ∉ F := by
  let Q := mat (linearSpan T)
  let N : ℝ := ∏ p, ((n p+1:ℕ):ℝ)
  let M : Matrix (I n) (I n) ℝ := BooleanProjector.BlockSum n F
  let A : Matrix (I n) (I n) ℝ := whole n
  let B : Matrix (I n) (I n) ℝ := tensor (fun p => basis (n p))
  let C : Matrix (I n) (I n) ℝ := tensor (fun p => invBasis (n p))
  have hCB : C * B = 1 := BooleanProjector.inv_eigen n (fun _ => by positivity)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hK : linearSpan T ≤ LinearMap.ker (projLinear n) :=
    Submodule.span_le.mpr (fun v hv => (hle hv).2)
  have hAQ : A*Q=0 := by
    ext i j
    have hh := hK ((linearSpan T).starProjection_apply_mem (coordBasis j))
    change projLinear n ((linearSpan T).starProjection (coordBasis j)) = 0 at hh
    have h := congrArg (fun x : V n => x i) hh
    change (∑ k, whole n i k * ((linearSpan T).starProjection (coordBasis j)) k) = 0 at h
    simpa only [A,Q,Matrix.mul_apply,mat_apply,Matrix.zero_apply] using h
  have hAM : A*M=0 := by
    change A*(BooleanProjector.BlockSum n F) = 0
    rw [← hmat,mul_smul_comm]
    change N • (A*Q) = _
    rw [hAQ,smul_zero]
  let D := diagonal (fun b : I n => if BooleanModRank.active n b ∈ F then N else 0)
  let E' := diagonal (fun b : I n => if BooleanModRank.active n b = univ then N else 0)
  have hMB : M*B=B*D := BoundaryMatrix.diagonalize_blocks n F
  have hAB : A*B=B*E' := by
    change tensor (fun p => (scaledProjector (n p) true : Matrix _ _ ℝ)) * B = _
    simpa only [B,E',N,mem_univ,decide_true] using
      (BooleanModRank.projector_diag (K := ℝ) n (univ : Finset P))
  have h : B*E'*D = 0 := by
    rw [← hAB,mul_assoc,← hMB,← mul_assoc,hAM,zero_mul]
  have hED : E'*D=0 := by
    have hh := congrArg (C * ·) h
    simpa only [← mul_assoc,hCB,one_mul,mul_zero] using hh
  intro hf
  let b₀ : I n := fun p => ⟨1,by have := hn p; omega⟩
  have hb : BooleanModRank.active n b₀ = univ := by
    ext p
    have H : b₀ p ≠ 0 := by intro h; have := congrArg Fin.val h; simp [b₀] at this
    simp [BooleanModRank.active,H]
  have hh := congrFun (congrFun hED b₀) b₀
  simp only [E',D,diagonal_mul_diagonal,diagonal_apply_eq,hb,ite_eq_left hf,ite_true,Matrix.zero_apply] at hh
  exact (mul_ne_zero hN hN) hh

theorem high_relation_covol :
    ∃ c : ℝ, 0 < c ∧ ∀ Y : ℕ, 2 ≤ Y →
      ∀ H : Finset ℕ, (∀ p ∈ H, p.Prime ∧ Y < p) →
      ∀ L ≤ relationLattice (BoundaryTransport.n H),
        (c*Real.sqrt Y) ^ latticeRank L ≤ covolume L := by
  obtain ⟨D,hD,hM⟩ := ColourMertens.euler_prefix_bound_scaled
  refine ⟨Real.exp (-D),Real.exp_pos _,?_⟩
  intro Y hY H hH
  let n := BoundaryTransport.n H
  let G := relationLattice n
  let a := Real.exp (-D) * Real.sqrt Y
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : IsDiscreteLattice G := integers_lat.mono (lattice_saturated n).le
  have hpr (p : BoundaryTransport.P H) : (n p+1).Prime := by
    dsimp [n,BoundaryTransport.n]
    rw [Nat.sub_add_cancel (hH _ p.property).1.one_lt.le]
    exact (hH _ p.property).1
  have hco (p q : BoundaryTransport.P H) (h : p ≠ q) : (n p+1).Coprime (n q+1) := by
    dsimp [n,BoundaryTransport.n]
    rw [Nat.sub_add_cancel (hH _ p.property).1.one_lt.le,
      Nat.sub_add_cancel (hH _ q.property).1.one_lt.le]
    exact (hH _ p.property).1.coprime_iff_not_dvd.mpr
      (fun d => h (Subtype.ext (((hH _ q.property).1.eq_one_or_self_of_dvd _ d).resolve_left
        (hH _ p.property).1.ne_one)))
  by_contra! hbad
  obtain ⟨T,hT,hinv⟩ := CovolReduction.invariant_bad hG ha zero_lt_one
    (fun W hW => by
      simpa only [one_pow] using (CovolReduction.covol_ge_one integers_lat integers_dual
        (hW.trans (lattice_saturated n).le))) hbad
  have hSat : IsSaturated T.1 (integers (I := I n)) :=
    ⟨T.2.le.trans (lattice_saturated n).le,fun v hv hs =>
      T.2.mem v ((lattice_saturated n).mem v hv (Submodule.span_mono T.2.le hs)) hs⟩
  obtain ⟨F,hQ,hR,hD'⟩ := projected_family n hSat hpr hco (fun σ =>
    hinv _ (stable_relationLattice n σ) (fun v _ => (permutation _).norm_map v))
  have hex := full_not_in_family n
    (fun p => by have := (hpr p).two_le; omega) T.2.le F hQ
  let S := BoundaryTransport.imageFamily H F
  have hrank : latticeRank T.1 = Boundary.rank S :=
    hR.trans (BoundaryTransport.weightRank_eq H F)
  have hnot : H ∉ S := by
    rw [← BoundaryTransport.imageSet_univ H]
    exact fun he => hex ((BoundaryTransport.mem_image_iff H univ F).mp he)
  have hdet : 2 * Real.log (covolume T.1) = Boundary.boundary H S := by
    rw [hD',Boundary.boundary,← Finset.sum_coe_sort H]
    apply sum_congr rfl
    intro p _
    have hpp : n p+1 = p.val := Nat.sub_add_cancel (hH _ p.property).1.one_lt.le
    rw [hpp,localRank,BoundaryTransport.local_weight H (fun p hp => (hH p hp).1)]
  have hT' := integers_lat.mono hSat.le
  have hPos : 0 < covolume T.1 := hT'.covol_pos
  have hPosR : 0 < latticeRank T.1 := by
    by_contra! hb
    have he := Nat.eq_zero_of_le_zero hb
    rw [he,pow_zero] at hT
    exact (CovolReduction.covol_ge_one integers_lat integers_dual hSat.le).not_gt hT
  have hh := Boundary.root_covolume_of_mertens
    (fun q hq => (hH q hq).1) (fun q hq => (hH q hq).2)
    (BoundaryTransport.family_subset H F) hnot (hrank ▸ hPosR) hPos
    (by omega : 0 < Y) (Real.exp_pos Real.eulerMascheroniConstant) hD
    (fun k hk => hM k (hY.trans hk)) hdet
  rw [← hrank] at hh
  change a ≤ covolume T.1 ^ (1 / (latticeRank T.1:ℝ)) at hh
  have H := pow_le_pow_left₀ ha.le hh (latticeRank T.1)
  rw [← Real.rpow_mul_natCast hPos.le,div_mul_cancel₀ _ (by exact_mod_cast hPosR.ne'),Real.rpow_one] at H
  exact H.not_gt hT

end
end Unity.CyclotomicLattice
