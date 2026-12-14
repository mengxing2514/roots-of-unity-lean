module

public import UnityRelations.LeafGeometryProjection
public import UnityRelations.RoughRowCounting

/-! # Counting one affine fibre of low row sums -/

@[expose] public section
noncomputable section
namespace Unity.LeafGeometry
open Finset Submodule Real
open QL QL.Euclid QL.ReverseMinkowski
open scoped Classical

variable {α : Type} [Fintype α] {n d : ℕ} {E : ℝ} {z : ℂ}

/-- Restrict the mixed lattice to the rows actually in use before applying
the rank bound. This is where the dependence on the high order disappears. -/
theorem Family.count (F : Family α n d E z) (hd : Squarefree d) (hc : n.Coprime d)
    {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (hsA : s ≤ A)
    (hst : ∀ W ≤ CyclotomicMixed.mixed (axes n) (axes d),
      A ^ latticeRank W ≤ covolume W) :
    (Fintype.card α : ℝ) ≤ Real.exp
      (π*E/s^2 + rankGaussianConstant*((F.active.card : ℝ) * d)*Real.exp (-π*A^2/(200*s^2))) := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    rw [Fintype.card_eq_zero_iff.mpr h,Nat.cast_zero]
    exact (Real.exp_pos _).le
  | inr h =>
    obtain ⟨b⟩ := h
    let L := CyclotomicMixed.mixed (axes n) (axes d)
    let S := F.active ×ˢ (univ : Finset (Coord d))
    let W := L ⊓ (supported S).restrictScalars ℤ
    have hw : IsDiscreteLattice W := (CyclotomicMixed.discrete _ _).mono inf_le_left
    have hs' (U : Submodule ℤ (Space n d)) (hU : U ≤ W) :
        A ^ latticeRank U ≤ covolume U := hst U (hU.trans inf_le_left)
    let v (x : α) := point (F.c x)
    have hdif (x : α) : v x - v b ∈ W :=
      ⟨point_diff hc _ _ ((F.weight x).trans (F.weight b).symm),
        Submodule.sub_mem _ (F.mem x) (F.mem b)⟩
    let e : α ↪ W :=
      ⟨fun x => ⟨v x - v b,hdif x⟩,fun _ _ he =>
        F.inj (sub_left_inj.mp (congrArg Subtype.val he))⟩
    have hbound (u : W) (hu : u ∈ univ.map e) : ‖(u : Space n d) + v b‖^2 ≤ E := by
      obtain ⟨x,_,rfl⟩ := mem_map.mp hu
      change ‖v x - v b + v b‖^2 ≤ E
      rw [sub_add_cancel]
      exact (point_norm_sq _).trans (F.energy x)
    have hcount := affine_card_le_rank_exp hw hA hs hsA hs' (v b) (univ.map e) E hbound
    rw [card_map,card_univ] at hcount
    let _ : IsDiscreteLattice W := hw
    have hdim : latticeRank W ≤ F.active.card * d := by
      rw [IsDiscreteLattice.rk_eq_finrank_linearSpan]
      have hc' : linearSpan W ≤ supported S := span_le.mpr (fun _ hv => hv.2)
      exact ((Submodule.finrank_mono hc').trans (supported_rank S)).trans_eq
        (by unfold S; rw [card_product,card_univ,card_coord hd])
    refine hcount.trans (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hdim) RoughRowCounting.rankGaussian_nonneg)
      (Real.exp_pos _).le

end Unity.LeafGeometry
end
