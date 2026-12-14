module

public import UnityRelations.CyclotomicLattice
public import UnityRelations.RelationAxes
public import LrrCompat.AffineCount
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The terminal Gaussian estimate for actual bounded integer relations, when
all supports lie in one finite coordinate envelope. -/
namespace Unity.RoughTerminal

open Finset Real
open CyclotomicBox
open QL QL.Euclid QL.CoordinateProjector QL.CoordinateReduction QL.ReverseMinkowski
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

section Coordinates
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem intCoord_inj : Function.Injective (intCoord (I := I)) := by
  intro f g h
  funext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun x : E I => x i) h)

private theorem mem_coordinate_span (C : Finset I) (c : I → ℤ)
    (hc : ∀ i, c i ≠ 0 → i ∈ C) :
    intCoord c ∈ Submodule.span ℝ (↑(C.image coordBasis) : Set (E I)) := by
  classical
  have hr : ∑ i, (c i : ℝ) • coordBasis i = intCoord c := by
    have h := (coordBasis (I := I)).sum_repr (intCoord c)
    convert h using 2
    simp [coordBasis,EuclideanSpace.basisFun_repr,intCoord_apply]
  rw [← hr]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : c i = 0
  · simp [hi]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      (mem_image.mpr ⟨i,hc i hi,rfl⟩))

omit [DecidableEq I] in
private theorem intCoord_norm_sq (c : I → ℤ) (j : ℕ) {K : ℝ} (_hK : 0 ≤ K)
    (hs : (univ.filter (fun i => c i ≠ 0)).card = j)
    (hc : ∀ i, |(c i : ℝ)| ≤ K) :
    ‖intCoord c‖^2 ≤ K^2*j := by
  classical
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [intCoord_apply,Real.norm_eq_abs]
  have hsum : (∑ i : I, |(c i:ℝ)|^2) =
      ∑ i ∈ univ.filter (fun i => c i ≠ 0), |(c i:ℝ)|^2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : c i = 0 <;> simp [h]
  rw [hsum]
  calc
    _ ≤ ∑ _i ∈ univ.filter (fun i => c i ≠ 0), K^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hc i) _
    _ = _ := by rw [sum_const,hs,nsmul_eq_mul,mul_comm]

theorem coordinate_family {G : Submodule ℤ (E I)}
    (hG : IsDiscreteLattice G) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hsa : s ≤ a)
    (stable : ∀ W ≤ G, a ^ latticeRank W ≤ covolume W)
    (C : Finset I) (F : Finset (I → ℤ)) (j : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ c ∈ F, intCoord c ∈ G ∧
      (univ.filter (fun i => c i ≠ 0)).card = j ∧
      (∀ i, c i ≠ 0 → i ∈ C) ∧ (∀ i, |(c i:ℝ)| ≤ K)) :
    (F.card : ℝ) ≤ exp (π*(K^2*j)/s^2 +
      rankGaussianConstant * C.card * exp (-π*a^2/(200*s^2))) := by
  classical
  let T : Submodule ℝ (E I) := Submodule.span ℝ (↑(C.image coordBasis) : Set (E I))
  let W := G ⊓ T.restrictScalars ℤ
  have hW : W ≤ G := inf_le_left
  have hWlat := hG.mono hW
  have hstab (U : Submodule ℤ (E I)) (hU : U ≤ W) :=
    stable U (hU.trans hW)
  have hsub : linearSpan W ≤ T := Submodule.span_le.mpr (fun _ hz => hz.2)
  have hr : latticeRank W ≤ C.card := by
    rw [hWlat.rk_eq_finrank_linearSpan]
    refine (Submodule.finrank_mono hsub).trans ?_
    exact (finrank_span_finset_le_card (C.image coordBasis)).trans card_image_le
  let e : F ↪ W := ⟨fun c => ⟨intCoord c.val,(hc _ c.property).1,
    mem_coordinate_span C _ (hc _ c.property).2.2.1⟩,fun _ _ h =>
      Subtype.ext (intCoord_inj (congrArg Subtype.val h))⟩
  let S := F.attach.map e
  have hS : S.card = F.card := by simp [S]
  have hB (v : W) (hv : v ∈ S) : ‖(v : E I) + 0‖^2 ≤ K^2*j := by
    obtain ⟨c,_,rfl⟩ := mem_map.mp hv
    rw [add_zero]
    exact intCoord_norm_sq c.val j hK (hc _ c.property).2.1 (hc _ c.property).2.2.2
  have h := affine_card_le_rank_exp hWlat ha hs hsa hstab 0 S _ hB
  rw [hS] at h
  have hc₀ : 0 ≤ rankGaussianConstant := by
    unfold rankGaussianConstant
    have he : exp (-π / 200) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith [pi_pos])
    exact div_nonneg (by norm_num) (by linarith)
  refine h.trans (exp_le_exp.mpr (add_le_add_right ?_ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hc₀)
    (exp_pos _).le

end Coordinates

/-- Quantitative terminal count, uniform in the finite set of rough axes. -/
theorem terminal_count :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Y : ℕ), 2 ≤ Y → 1 ≤ log (Y:ℝ) →
      ∀ (R : Finset ℕ), (∀ p ∈ R, p.Prime ∧ Y < p) →
      ∀ (C : Finset (Digits (BoundaryTransport.n R))) (j : ℕ) (K : ℝ), 0 ≤ K →
      (C.card : ℝ) ≤ j * exp ((log (Y:ℝ))^16) →
      ∀ (F : Finset (Digits (BoundaryTransport.n R) → ℤ)),
      (∀ c ∈ F, PrimeCycle.total (BoundaryTransport.n R) c = 0 ∧
        (RelationAxes.support (BoundaryTransport.n R) c).card = j ∧
        (∀ i, c i ≠ 0 → i ∈ C) ∧ (∀ i, |(c i:ℝ)| ≤ K)) →
      (F.card : ℝ) ≤ exp ((j:ℝ)*A*(K^2*(log (Y:ℝ))^16/Y+exp (-(log (Y:ℝ))^16))) := by
  obtain ⟨d,hd,hstable⟩ := CyclotomicLattice.high_relation_covol
  let A := max 1 (max (π*200/d^2) rankGaussianConstant)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A,hA,?_⟩
  intro Y hY hlog R hR C j K hK hC F hF
  let n := BoundaryTransport.n R
  let L := (log (Y:ℝ))^16
  let a := d*sqrt (Y:ℝ)
  let s := a / sqrt (200*L)
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hL0 : 0 < L := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hs : 0 < s := by unfold s; positivity
  have hsA : s ≤ a := by
    unfold s
    apply div_le_self ha.le
    rw [← sqrt_one]
    exact sqrt_le_sqrt (by linarith : 1 ≤ 200*L)
  have hsq : s^2 = (d^2*(Y:ℝ))/(200*L) := by
    unfold s a
    rw [div_pow,mul_pow,sq_sqrt hY0.le,sq_sqrt (by positivity)]
  have hp (p : BoundaryTransport.P R) : (n p+1).Prime := by
    have hh := (hR p p.property).1
    simpa [n,BoundaryTransport.n,Nat.sub_add_cancel hh.one_lt.le] using hh
  have eqAxis (p : BoundaryTransport.P R) : n p+1 = p.val :=
    Nat.sub_add_cancel (hR p p.property).1.one_lt.le
  have hco (p q : BoundaryTransport.P R) (h : p ≠ q) : (n p+1).Coprime (n q+1) := by
    rw [eqAxis,eqAxis]
    exact (Nat.coprime_primes (hR p p.property).1 (hR q q.property).1).mpr
      (fun h' => h (Subtype.ext h'))
  have hRel := CyclotomicLattice.lattice_saturated n
  have h := coordinate_family (integers_lat.mono hRel.le) ha hs hsA (hstable Y hY R hR)
    C F j hK fun v hv => ⟨CyclotomicLattice.total_mem_lattice n hp hco v (hF v hv).1,
      (hF v hv).2.1,(hF v hv).2.2⟩
  refine h.trans (exp_le_exp.mpr ?_)
  have hE : -π*a^2/(200*s^2) = -π*L := by
    rw [hsq]
    unfold a
    rw [mul_pow,sq_sqrt hY0.le]
    field_simp
  have hG : 0 ≤ rankGaussianConstant := by
    unfold rankGaussianConstant
    have he : exp (-π / 200) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith [pi_pos])
    exact div_nonneg (by norm_num) (by linarith)
  have hR₁ : π*(K^2*j)/s^2 ≤ (j:ℝ)*A*(K^2*L/(Y:ℝ)) := by
    rw [hsq]
    calc
      _ = (π*200/d^2)*((j:ℝ)*(K^2*L/(Y:ℝ))) := by field_simp
      _ ≤ A*((j:ℝ)*(K^2*L/(Y:ℝ))) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right 1 _)) (by positivity)
      _ = _ := by ring
  have hR₂ : rankGaussianConstant * C.card * exp (-π*a^2/(200*s^2)) ≤
      (j:ℝ)*A*exp (-L) := by
    rw [hE]
    calc
      _ ≤ rankGaussianConstant*((j:ℝ)*exp L)*exp (-π*L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hG) (exp_pos _).le
      _ = (j:ℝ)*rankGaussianConstant*exp ((1-π)*L) := by
        rw [sub_mul,one_mul,sub_eq_add_neg,exp_add]
        ring
      _ ≤ (j:ℝ)*A*exp (-L) := by
        have hP : 2 ≤ π := (by norm_num : (2:ℝ) ≤ 3).trans Real.pi_gt_three.le
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right 1 _)) (by positivity))
          (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hP hL0.le]))
          (exp_pos _).le (by positivity)
  rw [mul_add]
  exact add_le_add hR₁ hR₂

/-- The stopping rule is in x = log B coordinates; the envelope is
j times exp B. -/
theorem small_envelope {L x : ℝ} (hL : 0 < L) {j : ℕ}
    (hx : x ≤ 16*log L) {N : ℕ} (hN : (N:ℝ) ≤ j*exp (exp x)) :
    (N:ℝ) ≤ j*exp (L^16) := by
  refine hN.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  have he : log (L^16) = 16*log L := by simp [log_pow]
  rw [← he] at hx
  simpa only [exp_log (pow_pos hL 16)] using exp_le_exp.mpr hx

/-- A nonzero rooted minimal relation necessarily varies in some rough axis;
that entire prime axis must occur in its support. -/
theorem rooted_size_gt {Y : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ Y < p) {c : Digits (BoundaryTransport.n R) → ℤ}
    (hc : RelationAxes.Minimal (BoundaryTransport.n R) c) (hz : c 0 ≠ 0) :
    Y < (RelationAxes.support (BoundaryTransport.n R) c).card := by
  classical
  let n := BoundaryTransport.n R
  have hzero : 0 ∈ RelationAxes.support n c := (RelationAxes.mem_support n).mpr hz
  have hsecond : ∃ y ∈ RelationAxes.support n c, y ≠ 0 := by
    by_contra! h
    have hs : RelationAxes.support n c = {0} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr (h y hy),fun hy => by simpa [mem_singleton.mp hy] using hzero⟩
    have hh : PrimeCycle.total n c =
        ∑ y ∈ RelationAxes.support n c, (c y : ℂ)*PrimeCycle.value n y := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      have he : c y = 0 := by
        by_contra hne
        exact hy ((RelationAxes.mem_support n).mpr hne)
      simp [he]
    have he : (c 0 : ℂ) * PrimeCycle.value n 0 = 0 := by
      have hk := hc.1
      change PrimeCycle.total n c = 0 at hk
      rwa [hh,hs,sum_singleton] at hk
    exact hz (Int.cast_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (PrimeCycle.root n 0).property.ne_zero))
  obtain ⟨y,hy,hne⟩ := hsecond
  have haxis : ∃ p : BoundaryTransport.P R, y p ≠ (0 : Digits n) p := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨p,hp⟩ := haxis
  have eqAxis (i : BoundaryTransport.P R) : n i+1 = i.val :=
    Nat.sub_add_cancel (hR i i.property).1.one_lt.le
  have hpr (i : BoundaryTransport.P R) : (n i+1).Prime := by
    rw [eqAxis]
    exact (hR i i.property).1
  have hco (i l : BoundaryTransport.P R) (h : i ≠ l) : (n i+1).Coprime (n l+1) := by
    rw [eqAxis,eqAxis]
    exact (Nat.coprime_primes (hR i i.property).1 (hR l l.property).1).mpr
      (fun h' => h (Subtype.ext h'))
  have h := RelationAxes.axis_bound n hpr hco hc hy hzero hp
  rw [eqAxis] at h
  exact (hR p p.property).2.trans_le h


end
end Unity.RoughTerminal
