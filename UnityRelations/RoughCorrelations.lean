module

public import UnityRelations.RoughEmbedding
public import UnityRelations.RoughRowKernel
public import UnityRelations.RoughGeometry

@[expose] public section
namespace Unity.RoughCorrelations

open Finset CyclotomicBox CyclotomicGram CyclotomicLattice CyclotomicProduct RoughEmbedding
open QL.CoordinateReduction
open scoped BigOperators Classical InnerProductSpace
noncomputable section

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (s : P → ℕ) (m : Q → ℕ)

omit [DecidableEq P] [DecidableEq Q] in
theorem gram_join (x y : Digits s × Digits m) :
    gram (Sum.elim s m) (join s m x) (join s m y) =
      gram s x.1 y.1 * gram m x.2 y.2 := by
  unfold gram
  exact Fintype.prod_sum_type _

theorem whole_gram {P : Type} [Fintype P] [DecidableEq P]
    (n : P → ℕ) (hn : ∀ p, 0 < n p) (x y : Digits n) :
    whole n x y = (∏ p, (n p:ℝ)) * gram n x y := by
  unfold gram
  rw [whole_apply,← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  have hp : (n p:ℝ) ≠ 0 := by exact_mod_cast (hn p).ne'
  by_cases h : x p = y p <;> simp [CyclotomicGram.entry,h,hp]

abbrev Coef := Digits m → Digits s → ℤ

def locVec (c : Coef s m) (x : Digits m) : RoughEmbedding.V s := vector s (c x)

def corrAll (c : Coef s m) (x : Digits m) : RoughEmbedding.V s :=
  ∑ y, gram m x y • locVec s m c y

omit [Fintype Q] [DecidableEq Q] in
theorem locVec_sub (c d : Coef s m) (x : Digits m) :
    locVec s m (c-d) x = locVec s m c x - locVec s m d x := by
  simp [locVec,vector,Int.cast_sub,sub_smul,sum_sub_distrib]

theorem corrAll_sub (c d : Coef s m) (x : Digits m) :
    corrAll s m (c-d) x = corrAll s m c x - corrAll s m d x := by
  simp [corrAll,locVec_sub,smul_sub,sum_sub_distrib]

theorem corrAll_inner (hs : ∀ p, 0 < s p) (c : Coef s m) (x : Digits m) (a : Digits s) :
    ⟪atom s a,corrAll s m c x⟫_ℝ =
      ∑ y, ∑ b, gram m x y * (c y b:ℝ) * gram s a b := by
  simp only [corrAll,locVec,vector,inner_sum,real_inner_smul_right,inner_atom s hs]
  refine sum_congr rfl (fun y _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- Zero projected row forces zero exact middle correlations, by
testing its coordinates against the small conjugate root vectors. -/
theorem projected_zero_corr (hs : ∀ p, 0 < s p) (hm : ∀ p, 0 < m p)
    (c : Coef s m)
    (hc : CyclotomicProjected.projection (Sum.elim s m)
      (intCoord (split s m (fun a x => c x a))) = 0) :
    ∀ x, corrAll s m c x = 0 := by
  let n := Sum.elim s m
  have hn : ∀ p, 0 < n p := by intro p; cases p; exact hs _; exact hm _
  let C : ℝ := ∏ p, (n p:ℝ)
  have hC : 0 < C := by dsimp [C]; exact prod_pos (fun p _ => by exact_mod_cast hn p)
  have hall (x : Digits m) (a : Digits s) : ⟪atom s a,corrAll s m c x⟫_ℝ = 0 := by
    let b := join s m (a,x)
    have h := congrArg (fun z : CyclotomicLattice.V n => z b) hc
    rw [CyclotomicProjected.projection_coordinate] at h
    change (CyclotomicProjected.denom n)⁻¹ *
      (∑ u : Digits n, whole n b u * (split s m (fun a x => c x a) u : ℝ)) = 0 at h
    have hz := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (CyclotomicProjected.denom_pos n).ne')
    rw [← (joined s m).sum_comp (fun u => whole n b u *
      (split s m (fun a x => c x a) u : ℝ)),Fintype.sum_prod_type,sum_comm] at hz
    have he : (∑ x' : Digits m, ∑ a' : Digits s,
      whole n b (joined s m (a',x')) * (split s m (fun a x => c x a) (joined s m (a',x')) : ℝ))
        = C * ⟪atom s a,corrAll s m c x⟫_ℝ := by
      rw [corrAll_inner s m hs,Finset.mul_sum]
      refine sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun a' _ => ?_)
      change whole n (join s m (a,x)) (join s m (a',y))*(c y a':ℝ) = _
      rw [whole_gram n hn,gram_join]
      ring
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hC.ne'
  intro x
  apply norm_eq_zero.mp
  have hinner : ⟪corrAll s m c x,corrAll s m c x⟫_ℝ = 0 := by
    conv_lhs => lhs; unfold corrAll locVec vector
    simp only [sum_inner,real_inner_smul_left,hall,mul_zero,sum_const_zero]
  rw [real_inner_self_eq_norm_sq] at hinner
  exact (mul_eq_zero.mp (by simpa only [pow_two] using hinner)).elim id id

theorem projected_eq_corr (hs : ∀ p, 0 < s p) (hm : ∀ p, 0 < m p)
    (c d : Coef s m)
    (hc : CyclotomicProjected.projection (Sum.elim s m) (intCoord (split s m (fun a x => c x a))) =
      CyclotomicProjected.projection (Sum.elim s m) (intCoord (split s m (fun a x => d x a)))) :
    corrAll s m c = corrAll s m d := by
  have h : intCoord (split s m (fun a x => (c-d) x a)) =
      intCoord (split s m (fun a x => c x a)) - intCoord (split s m (fun a x => d x a)) := by
    apply WithLp.ofLp_injective 2
    funext i
    exact Int.cast_sub _ _
  have hh := projected_zero_corr s m hs hm (c-d)
    (by rw [h,map_sub,hc,sub_self])
  funext x
  exact sub_eq_zero.mp ((corrAll_sub s m c d x).symm.trans (hh x))

theorem joint_energy (hs : ∀ p, 0 < s p) (hm : ∀ q, 0 < m q)
    (c : Coef s m) :
    ‖vector (Sum.elim s m) (split s m (fun a x => c x a))‖^2 =
      ∑ x, ⟪locVec s m c x,corrAll s m c x⟫_ℝ := by
  let n := Sum.elim s m
  have hn : ∀ p, 0 < n p := by intro p; cases p; exact hs _; exact hm _
  rw [← real_inner_self_eq_norm_sq,vector_inner n hn]
  let f (u v : Digits n) := (split s m (fun a x => c x a) u : ℝ) *
    (split s m (fun a x => c x a) v : ℝ)*gram n u v
  change (∑ u, ∑ v, f u v) = _
  let e := joined s m
  have H : (∑ u, ∑ v, f u v) = ∑ x : Digits m, ∑ a : Digits s, ∑ y : Digits m, ∑ b : Digits s,
      f (e (a,x)) (e (b,y)) := by
    calc
      _ = ∑ u : Digits s × Digits m, ∑ v, f (e u) v :=
        (e.sum_comp (fun u => ∑ v, f u v)).symm
      _ = ∑ u : Digits s × Digits m, ∑ v : Digits s × Digits m, f (e u) (e v) :=
        sum_congr rfl (fun u _ => (e.sum_comp (fun v => f (e u) v)).symm)
      _ = _ := by
        simp only [Fintype.sum_prod_type]
        rw [sum_comm]
        refine sum_congr rfl (fun x _ => sum_congr rfl (fun a _ => ?_))
        exact sum_comm
  rw [H]
  apply sum_congr rfl
  intro x _
  simp only [corrAll,inner_sum,real_inner_smul_right,locVec,vector_inner s hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    change (c x a:ℝ)*(c y b:ℝ)*gram n (join s m (a,x)) (join s m (b,y)) =
      gram m x y * ((c x a:ℝ)*(c y b:ℝ)*gram s a b)
    rw [gram_join]
    ring

end
end Unity.RoughCorrelations
