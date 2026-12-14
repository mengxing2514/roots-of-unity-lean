module

public import UnityRelations.CorrelationQuotient
public import Mathlib.Basic.Complex.Basic

/-! # Conditional signed geometric weights at one leaf -/

@[expose] public section
noncomputable section
namespace Unity.LeafShift
open Unity.Correlation Finset
open scoped Classical

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

def joint (a : ι → G) (b : ι → ℂ) (i : ι) : G × ℂ := (a i, b i)

theorem joint_value (a : ι → G) (b : ι → ℂ) (u : Config ι) :
    value (joint a b) u = (value a u, value b u) := by
  apply Prod.ext
  · exact (value_map (AddMonoidHom.fst G ℂ) (joint a b) u).symm
  · exact (value_map (AddMonoidHom.snd G ℂ) (joint a b) u).symm

/-- The conditional distribution of the new linear form, given the previous ones. -/
def prob (a : ι → G) (b : ι → ℂ) (t : ι → ℝ) (x : G) (y : ℂ) : ℝ :=
  F (joint a b) t (x,y) / F a t x

theorem prob_nonneg (a : ι → G) (b : ι → ℂ) (ht : ∀ i, 0 ≤ t i) (x : G) (y : ℂ) :
    0 ≤ prob a b t x y :=
  div_nonneg (F_nonneg _ ht _) (F_nonneg _ ht _)

theorem origin_pos (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    0 < F a t 0 := lt_of_lt_of_le zero_lt_one (one_le_F_zero _ ht hlt)

theorem prob_zero_pos (a : ι → G) (b : ι → ℂ) (ht : ∀ i, 0 ≤ t i)
    (hlt : ∀ i, t i < 1) : 0 < prob a b t 0 0 :=
  div_pos (origin_pos (joint a b) ht hlt) (origin_pos _ ht hlt)

theorem joint_hasSum (a : ι → G) (b : ι → ℂ) (ht : ∀ i, 0 ≤ t i)
    (hlt : ∀ i, t i < 1) (x : G) :
    HasSum (fun y : ℂ => F (joint a b) t (x,y)) (F a t x) := by
  have h : HasSum (fun z : Config ι => if value a z = x then weight t z else 0)
      (F a t x) := (summable_restrict (summable_weight ht hlt) (fun z => value a z = x)).hasSum
  refine (h.tsum_fiberwise (value b)).congr_fun fun y => ?_
  rw [_root_.tsum_subtype (value b ⁻¹' {y}) (fun z => if value a z = x then weight t z else 0)]
  unfold F
  refine tsum_congr fun z => ?_
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, joint_value, Prod.mk.injEq]
  by_cases ha : value a z = x <;> by_cases hb : value b z = y <;> simp [ha,hb]

theorem prob_hasSum (a : ι → G) (b : ι → ℂ) (ht : ∀ i, 0 ≤ t i)
    (hlt : ∀ i, t i < 1) {x : G} (hx : 0 < F a t x) :
    HasSum (prob a b t x) 1 := by
  have h := (joint_hasSum a b ht hlt x).div_const (F a t x)
  rw [div_self hx.ne'] at h
  exact h

theorem prob_le_one (a : ι → G) (b : ι → ℂ) (ht : ∀ i, 0 ≤ t i)
    (hlt : ∀ i, t i < 1) {x : G} (hx : 0 < F a t x) (y : ℂ) :
    prob a b t x y ≤ 1 := by
  have h := prob_hasSum a b ht hlt hx
  exact (h.summable.le_tsum y (fun z _ => prob_nonneg a b ht x z)).trans h.tsum_eq.le

end Unity.LeafShift
end
