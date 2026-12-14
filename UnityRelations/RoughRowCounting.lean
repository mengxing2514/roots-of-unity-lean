module

public import UnityRelations.RoughRowKernel
public import LrrCompat.RowCovol
public import LrrCompat.AffineCount

@[expose] public section

/-! A common deleted reference row in each reference axis gives complete
cyclotomic separation. The resulting projected row arrays have a
rank-controlled Gaussian encoding. -/
namespace Unity.RoughRowCounting

open Finset Submodule CyclotomicBox CyclotomicLattice RoughRowKernel
open QL QL.Euclid QL.CoordinateProjector QL.CoordinateReduction QL.TensorLift QL.ReverseMinkowski
open scoped BigOperators Classical Pointwise
noncomputable section

variable {P Q R : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype R] [DecidableEq R] (n : P → ℕ) (m : Q → ℕ) (k : R → ℕ)

abbrev Grid := I k × (I n × I m)
abbrev CSpace := E (Grid n m k)
abbrev Arr := Grid n m k → ℤ

def pm : CSpace n m k →ₗ[ℝ] CSpace n m k :=
  { toFun := fun v => WithLp.toLp 2 (fun rij =>
      CyclotomicProjected.projection m (WithLp.toLp 2 (fun l => v (rij.1,rij.2.1,l))) rij.2.2)
    map_add' := by
      intro v w
      apply WithLp.ofLp_injective 2
      funext rij
      exact congrArg (fun x : V m => x rij.2.2) ((CyclotomicProjected.projection m).map_add
        (WithLp.toLp 2 (fun l => v (rij.1,rij.2.1,l)))
        (WithLp.toLp 2 (fun l => w (rij.1,rij.2.1,l))))
    map_smul' := by
      intro a v
      apply WithLp.ofLp_injective 2
      funext rij
      exact congrArg (fun x : V m => x rij.2.2) ((CyclotomicProjected.projection m).map_smul a
        (WithLp.toLp 2 (fun l => v (rij.1,rij.2.1,l)))) }

def read (c : Arr n m k) : CSpace n m k := pm n m k (intCoord c)

omit [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] in
theorem read_sub (c d : Arr n m k) :
    read n m k (c-d) = read n m k c - read n m k d := by
  unfold read
  have h : intCoord (c-d) = intCoord c - intCoord d := by
    apply WithLp.ofLp_injective 2
    funext i
    exact Int.cast_sub _ _
  rw [h,map_sub]

omit [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] in
theorem read_row (c : Arr n m k) (z : I k) :
    TensorLift.row (read n m k c) z = projected n m (fun i j => c (z,i,j)) := rfl

def total (c : Arr n m k) : ℂ :=
  ∑ z, ∑ i, ∑ j, (c (z,i,j):ℂ) * (PrimeCycle.value k z * (PrimeCycle.value m j * PrimeCycle.value n i))

theorem total_sub (c d : Arr n m k) : total n m k (c-d) = total n m k c - total n m k d := by
  simp only [total,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

abbrev U := RowCovol.rowLattice (R := I k) (CyclotomicMixed.mixed n m)

theorem read_difference (a : I k) (c d : Arr n m k)
    (hp : ∀ q, (Sum.elim k (Sum.elim m n) q+1).Prime)
    (hco : ∀ q t, q ≠ t → (Sum.elim k (Sum.elim m n) q+1).Coprime
      (Sum.elim k (Sum.elim m n) t+1))
    (hc : total n m k c = 0) (hd : total n m k d = 0)
    (hEq : ∀ z i j, (∃ q, z q = a q) → c (z,i,j) = d (z,i,j)) :
    read n m k c - read n m k d ∈ U n m k := by
  rw [← read_sub]
  let e := c-d
  have he : total n m k e = 0 := by simp [e,total_sub,hc,hd]
  let ce (z : I k) (t : I (Sum.elim m n)) := e (z,(fun p => t (.inr p)),fun q => t (.inl q))
  have hce (z : I k) : ce z = CyclotomicProduct.split m n (fun j i => e (z,i,j)) := rfl
  have h₀ : (∑ z, ∑ t, (ce z t : ℂ) * (PrimeCycle.value k z * PrimeCycle.value (Sum.elim m n) t)) = 0 := by
    rw [← he,total]
    apply sum_congr rfl
    intro z _
    let g := CyclotomicProduct.joined m n
    rw [← (Equiv.sum_comp g (fun t => (ce z t : ℂ) * (PrimeCycle.value k z *
      PrimeCycle.value (Sum.elim m n) t))),Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl (fun j _ => by
      change (e (z,i,j):ℂ) * (PrimeCycle.value k z *
        PrimeCycle.value (Sum.elim m n) (CyclotomicProduct.join m n (j,i))) = _
      rw [CyclotomicProduct.value_join])
  have hind := missing_basis k (fun p => hp (.inl p))
    (fun p q h => hco (.inl p) (.inl q) (Sum.inl_injective.ne h)) a
  have hslice := CyclotomicProduct.independent_left k (Sum.elim m n) ce
    {z | ∀ q, z q ≠ a q} hind
    (fun z t hz => by
      change ¬ ∀ q, z q ≠ a q at hz
      push Not at hz
      change e _ = _
      exact sub_eq_zero.mpr (hEq _ _ _ hz)) hp hco h₀
  apply (tensor_ambient_rows _ _).mpr
  intro z
  rw [read_row]
  apply projected_mixed n m _ (fun p => hp (.inr p))
    (fun p q h => hco (.inr p) (.inr q) (Sum.inr_injective.ne h))
  rw [← CyclotomicProduct.total_split]
  exact hslice z

theorem pm_norm (x : CSpace n m k) : ‖pm n m k x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro i _
  let v : V m := WithLp.toLp 2 (fun j => x (z,i,j))
  have h := (CyclotomicProjected.space m).norm_starProjection_apply_le v
  change ‖((CyclotomicProjected.space m).starProjection.toLinearMap) v‖ ≤ ‖v‖ at h
  rw [← CyclotomicProjected.projection_eq] at h
  have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  simpa only [EuclideanSpace.real_norm_sq_eq,pm,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,v] using hh

theorem read_norm (c : Arr n m k) (j : ℕ) {H : ℝ}
    (hs : (univ.filter (fun i => c i ≠ 0)).card = j)
    (hc : ∀ i, |(c i:ℝ)| ≤ H) : ‖read n m k c‖^2 ≤ H^2*j := by
  apply ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (pm_norm n m k (intCoord c))).trans
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [intCoord_apply,Real.norm_eq_abs]
  have hsum : (∑ i : Grid n m k, |(c i:ℝ)|^2) =
      ∑ i ∈ univ.filter (fun i => c i ≠ 0), |(c i:ℝ)|^2 := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases e : c i = 0 <;> simp [e]
  rw [hsum]
  calc
    _ ≤ ∑ _i ∈ univ.filter (fun i => c i ≠ 0), H^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hc i) _
    _ = _ := by rw [sum_const,hs,nsmul_eq_mul,mul_comm]

theorem read_span (C : Finset (Grid n m k)) (c : Arr n m k)
    (hc : ∀ i, c i ≠ 0 → i ∈ C) :
    read n m k c ∈ Submodule.span ℝ (↑(C.image (pm n m k ∘ coordBasis)) : Set (CSpace n m k)) := by
  have h := (coordBasis (I := Grid n m k)).sum_repr (intCoord c)
  have hr : (∑ i, (c i:ℝ) • coordBasis i) = intCoord c := by
    convert h using 2
    simp [coordBasis,EuclideanSpace.basisFun_repr,intCoord_apply]
  unfold read
  rw [← hr,map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    by_cases he : c i = 0
    · simp [he]
    · rw [map_smul]
      exact smul_mem _ _ (subset_span (mem_image.mpr ⟨i,hc i he,rfl⟩))

theorem rankGaussian_nonneg : 0 ≤ rankGaussianConstant := by
  unfold rankGaussianConstant
  have he : Real.exp (-Real.pi / 200) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
  exact div_nonneg (by norm_num) (by linarith)

theorem count_reads
    (a : I k)
    (hp : ∀ q, (Sum.elim k (Sum.elim m n) q+1).Prime)
    (hco : ∀ q t, q ≠ t → (Sum.elim k (Sum.elim m n) q+1).Coprime
      (Sum.elim k (Sum.elim m n) t+1))
    {A s H : ℝ} (hA : 0 < A) (hs : 0 < s) (hsA : s ≤ A)
    (hA' : ∀ W ≤ CyclotomicMixed.mixed n m, A ^ latticeRank W ≤ covolume W)
    (C : Finset (Grid n m k)) (F : Finset (Arr n m k)) (j : ℕ)
    (hc : ∀ c ∈ F, total n m k c = 0 ∧
      (univ.filter (fun i => c i ≠ 0)).card = j ∧
      (∀ i, c i ≠ 0 → i ∈ C) ∧ (∀ i, |(c i:ℝ)| ≤ H))
    (hEq : ∀ c ∈ F, ∀ d ∈ F, ∀ z i l, (∃ q, z q = a q) → c (z,i,l) = d (z,i,l)) :
    ((F.image (read n m k)).card : ℝ) ≤ Real.exp
      (Real.pi*(H^2*j)/s^2 + rankGaussianConstant*C.card*Real.exp (-Real.pi*A^2/(200*s^2))) := by
  by_cases hf : F.Nonempty
  · obtain ⟨b,hb⟩ := hf
    let G := U n m k
    let cs := C.image (pm n m k ∘ coordBasis)
    let W := G ⊓ (Submodule.span ℝ (↑cs : Set (CSpace n m k))).restrictScalars ℤ
    have hG : IsDiscreteLattice G :=
      isTensor_vecTensor.isLat_tensorBy integers_lat (CyclotomicMixed.discrete n m)
    have hW : IsDiscreteLattice W := hG.mono inf_le_left
    have hstable (X : Submodule ℤ (CSpace n m k)) (hx : X ≤ W) :
        A ^ latticeRank X ≤ covolume X :=
      RowCovol.coproduct_bound (CyclotomicMixed.discrete n m) hA hA' X (hx.trans inf_le_left)
    have hh (x : CSpace n m k) (hx : x ∈ F.image (read n m k)) :
        x-read n m k b ∈ W := by
      obtain ⟨c,hc',rfl⟩ := mem_image.mp hx
      refine ⟨read_difference n m k a c b hp hco (hc c hc').1 (hc b hb).1
        (hEq c hc' b hb),?_⟩
      exact sub_mem (read_span n m k C c (hc c hc').2.2.1) (read_span n m k C b (hc b hb).2.2.1)
    let e : ↥(F.image (read n m k)) ↪ W :=
      ⟨fun x => ⟨x.val-read n m k b,hh x.val x.property⟩,
      fun x y h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))⟩
    let S := (F.image (read n m k)).attach.map e
    have hS : S.card = (F.image (read n m k)).card := by simp [S]
    have hBound (v : W) (hv : v ∈ S) :
        ‖(v:CSpace n m k)+read n m k b‖^2 ≤ H^2*j := by
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      have hx' := x.property
      obtain ⟨c,hc',he⟩ := mem_image.mp hx'
      change ‖x.val - read n m k b + read n m k b‖^2 ≤ _
      rw [sub_add_cancel,← he]
      exact read_norm n m k c j (hc c hc').2.1 (hc c hc').2.2.2
    have h := affine_card_le_rank_exp hW hA hs hsA hstable (read n m k b) S _ hBound
    rw [hS] at h
    let _ : IsDiscreteLattice W := hW
    have hdim : latticeRank W ≤ C.card := by
      rw [IsDiscreteLattice.rk_eq_finrank_linearSpan]
      have hspan : linearSpan W ≤ Submodule.span ℝ (↑cs : Set (CSpace n m k)) :=
        span_le.mpr fun _ hv => hv.2
      exact ((Submodule.finrank_mono hspan).trans (finrank_span_finset_le_card cs)).trans card_image_le
    refine h.trans (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hdim) rankGaussian_nonneg) (Real.exp_pos _).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf,Finset.image_empty,Finset.card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

end
end Unity.RoughRowCounting
