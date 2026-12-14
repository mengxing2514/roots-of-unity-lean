module

public import UnityRelations.CentreCover
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-! Turning the recovered correlations into a small connected
description of the occupied positions. This version works with a
single metric over all rows; the row metric separates different rows. -/
namespace Unity.RoughGeometry

open Finset CentreCover Relation
open scoped BigOperators Classical
noncomputable section

variable {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (S W : Finset X) (R : ℝ) (g : X → X → ℝ) (v : X → V) (m : X → ℝ)

def corr (T : Finset X) (x : X) : V := ∑ y ∈ T, g x y • v y

omit [PseudoMetricSpace X] in
theorem norm_corr_le (T : Finset X) (x : X) :
    ‖corr g v T x‖ ≤ ∑ y ∈ T, |g x y| * ‖v y‖ := by
  unfold corr
  simpa [norm_smul,Real.norm_eq_abs] using norm_sum_le T (fun y => g x y • v y)

omit [PseudoMetricSpace X] in
private theorem corr_bound (T : Finset X) (x : X) {H w : ℝ}
    (hw : 0 ≤ w)
    (h₁ : ∀ y ∈ T, ‖v y‖ ≤ H*m y) (h₂ : ∀ y ∈ T, |g x y| ≤ w) :
    ‖corr g v T x‖ ≤ (H*w) * ∑ y ∈ T, m y := by
  apply (norm_corr_le g v T x).trans
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  have h := mul_le_mul (h₂ y hy) (h₁ y hy) (norm_nonneg _) hw
  convert h using 1
  ring

theorem near_mass {H D E : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hE : E ≤ 1/2) (hunit : ∀ x, g x x = 1)
    (hm : ∀ y ∈ S, 0 ≤ m y) (hv : ∀ y ∈ S, ‖v y‖ ≤ H*m y)
    (hG : ∀ x y, x ≠ y → |g x y| ≤ D)
    (hsmall : ∀ x ∈ S, x ∉ W → ‖corr g v (near S R x) x‖ ≤ E)
    (htrue : ∀ x ∈ S, x ∉ W → 1 ≤ ‖v x‖)
    (x : X) (hx : x ∈ S) (hw : x ∉ W) :
    (1:ℝ)/2 ≤ (H*D) * ∑ y ∈ near S R x, m y := by
  let N := near S R x
  have hxN : x ∈ N := mem_near.mpr ⟨hx,by simpa using hR⟩
  have hdecomp : v x = corr g v N x - corr g v (N.erase x) x := by
    unfold corr
    rw [← add_sum_erase N _ hxN,hunit,one_smul,add_sub_cancel_right]
  have hT : ‖corr g v (N.erase x) x‖ ≤ (H*D) * ∑ y ∈ N.erase x, m y :=
    corr_bound g v m _ x hD
      (fun y hy => hv y (mem_near.mp (mem_erase.mp hy).2).1)
      (fun y hy => hG x y (mem_erase.mp hy).1.symm)
  have hmN : (∑ y ∈ N.erase x, m y) ≤ ∑ y ∈ N, m y :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun y hy _ => hm y (mem_near.mp hy).1)
  have h := norm_sub_le (corr g v N x) (corr g v (N.erase x) x)
  rw [← hdecomp] at h
  have H₁ := (htrue x hx hw).trans h
  have H₂ := (hsmall x hx hw)
  change ‖corr g v N x‖ ≤ E at H₂
  linarith only [H₁,H₂,hT,mul_le_mul_of_nonneg_left hmN (mul_nonneg hH hD),hE]

theorem near_subset_component (a x : X) (hx : x ∈ component S R a) :
    near S R x ⊆ component S R a := by
  intro y hy
  obtain ⟨hys,hxy⟩ := mem_near.mp hy
  obtain ⟨hxs,hax⟩ := mem_component.mp hx
  exact mem_component.mpr ⟨hys,hax.tail ⟨hxs,hys,hxy⟩⟩

theorem component_large {H T E C : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hend : H*C*(E+H*T*C) < 1)
    (hm : ∀ y ∈ S, 0 ≤ m y) (hv : ∀ y ∈ S, ‖v y‖ ≤ H*m y)
    (hG : ∀ x y, R < dist x y → |g x y| ≤ T)
    (hsmall : ∀ x ∈ S, x ∉ W → ‖corr g v (near S R x) x‖ ≤ E)
    (henergy : ∀ a ∈ S, Disjoint (component S R a) W →
      1 ≤ ∑ x ∈ component S R a, ‖v x‖ * ‖corr g v (component S R a) x‖)
    (a : X) (ha : a ∈ S) (haf : Disjoint (component S R a) W) :
    C < ∑ x ∈ component S R a, m x := by
  let F := component S R a
  let A := ∑ x ∈ F, m x
  have hA : 0 ≤ A := sum_nonneg (fun x hx => hm x (mem_component.mp hx).1)
  by_contra! hmA
  have hvF (x : X) (hx : x ∈ F) : ‖corr g v F x‖ ≤ E + H*T*A := by
    let N := near S R x
    have hNF : N ⊆ F := near_subset_component S R a x hx
    have hsplit : corr g v F x = corr g v N x + corr g v (F \ N) x := by
      unfold corr
      rw [add_comm,sum_sdiff hNF]
    have h₁ : ‖corr g v N x‖ ≤ E :=
      hsmall x (mem_component.mp hx).1 (fun hw => disjoint_left.mp haf hx hw)
    have h₂ : ‖corr g v (F \ N) x‖ ≤ H*T*∑ y ∈ F \ N, m y :=
      corr_bound g v m _ _ hT
        (fun y hy => hv y (mem_component.mp (mem_sdiff.mp hy).1).1)
        (fun y hy => hG _ _ (by
          by_contra! he
          exact (mem_sdiff.mp hy).2 (mem_near.mpr ⟨(mem_component.mp (mem_sdiff.mp hy).1).1, he⟩)))
    have hA₁ : (∑ y ∈ F \ N, m y) ≤ A :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun y hy _ => hm y (mem_component.mp hy).1)
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h₁
      (h₂.trans (mul_le_mul_of_nonneg_left hA₁ (mul_nonneg hH hT))))
  have hf : (∑ x ∈ F, ‖v x‖ * ‖corr g v F x‖) ≤ H*A*(E+H*T*A) := calc
    _ ≤ ∑ x ∈ F, (H*m x)*(E+H*T*A) := sum_le_sum fun x hx =>
      mul_le_mul (hv x (mem_component.mp hx).1) (hvF x hx) (norm_nonneg _) (by
        exact mul_nonneg hH (hm x (mem_component.mp hx).1))
    _ = _ := by rw [← sum_mul,← mul_sum]
  have hf' : H*A*(E+H*T*A) ≤ H*C*(E+H*T*C) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmA hH)
      (add_le_add_right (mul_le_mul_of_nonneg_left hmA (mul_nonneg hH hT)) E)
      (by positivity) (mul_nonneg hH hC)
  exact (henergy a ha haf).not_gt (hf.trans_lt (hf'.trans_lt hend))

end
end Unity.RoughGeometry
