module

public import UnityRelations.RowSpaceMultiRank

/-!
# Counting several rows with a common constraint

The set J records the coordinates still needed to identify the rows.
Inside one fibre of the next coordinate the remaining coordinates
suffice. This keeps the joint ambient space fixed during the induction.
-/

@[expose] public section

noncomputable section
namespace Unity.RowSpace
open scoped Classical
open Finset Module
variable {I : Type*} {m : ℕ} {C ρ : ℝ}

private theorem multi_step_cost (C ρ : ℝ)
    {u s b d : ℕ} (hd : d ≤ b) :
    C^(d+u) * ρ^u * (C^(b+u-d + 2*s) * ρ^s) =
      C^(b + 2*(u+s)) * ρ^(u+s) := by
  rw [mul_mul_mul_comm,← pow_add,← pow_add]
  rw [show d+u + (b+u-d + 2*s) = b + 2*(u+s) by omega]

/-- A version for any finite set of coordinates that separates the family.
The ambient index type may be infinite. -/
theorem Bound.selected (h : Bound C m ρ) (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (u : I → ℕ) (J : Finset I) (W : Submodule ℚ (I → ℂ)) [Module.Finite ℚ W]
    (F : Finset (I → Multiset ℂ))
    (hf : ∀ S ∈ F, (∀ i ∈ J, (S i).card = u i) ∧ Rows m W S)
    (hsep : ∀ S ∈ F, ∀ T ∈ F, (∀ i ∈ J, S i = T i) → S = T) :
    (F.card : ℝ) ≤ C^(finrank ℚ W + 2 * ∑ i ∈ J, u i) * ρ^(∑ i ∈ J, u i) := by
  have hC₀ := zero_le_one.trans hC
  induction J using Finset.induction_on generalizing W F with
  | empty =>
    have hcard : F.card ≤ 1 := Finset.card_le_one.mpr
      (fun S hS T hT => hsep S hS T hT (fun i hi => (notMem_empty i hi).elim))
    simp only [sum_empty, mul_zero, add_zero, pow_zero, mul_one]
    exact le_trans (by exact_mod_cast hcard : (F.card : ℝ) ≤ 1) (one_le_pow₀ hC)
  | @insert i J hi ih =>
    let B := F.image (fun S => S i)
    let fiber := fun T => F.filter (fun S => S i = T)
    let d := finrank ℚ (targets W i)
    let r := finrank ℚ W + u i - d
    let s := ∑ j ∈ J, u j
    have hd : d ≤ finrank ℚ W := (Nat.le_add_right _ _).trans_eq (targets_rank W i)
    have hB (T : Multiset ℂ) (hT : T ∈ B) :
        T.card = u i ∧ Row m (targets W i) T := by
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
      exact ⟨(hf S hS).1 i (mem_insert_self ..),(hf S hS).2.project i⟩
    have hcard := h (targets W i) (u i) B hB
    have hcount (T : Multiset ℂ) (hT : T ∈ B) :
        ((fiber T).card : ℝ) ≤ C^(r + 2*s) * ρ^s := by
      have hrow (S : I → Multiset ℂ) (hS : S ∈ fiber T) :
          (∀ j ∈ J, (S j).card = u j) ∧ Rows m (narrow W i T) S := by
        obtain ⟨hs,he⟩ := mem_filter.mp hS
        exact ⟨fun j hj => (hf S hs).1 j (mem_insert_of_mem hj),
          he ▸ (hf S hs).2.restrict i⟩
      have hsep' : ∀ S ∈ fiber T, ∀ S' ∈ fiber T, (∀ j ∈ J, S j = S' j) → S = S' := by
        intro S hS S' hS' he
        obtain ⟨hs,he₁⟩ := mem_filter.mp hS
        obtain ⟨hs',he₂⟩ := mem_filter.mp hS'
        apply hsep S hs S' hs'
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact he₁.trans he₂.symm
        · exact he j hj
      have hr : finrank ℚ (narrow W i T) ≤ r := by
        have hn := narrow_rank W i T
        rw [(hB T hT).1] at hn
        unfold r d
        omega
      exact (ih (narrow W i T) (fiber T) hrow hsep').trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.add_le_add_right hr _))
          (pow_nonneg hρ s))
    have he : F.card = ∑ T ∈ B, (fiber T).card :=
      card_eq_sum_card_fiberwise (s := F) (t := B) (f := fun S : I → Multiset ℂ => S i)
        (fun S hS => mem_image_of_mem (fun R : I → Multiset ℂ => R i) hS)
    rw [he,Nat.cast_sum,sum_insert hi]
    calc
      _ ≤ ∑ _ ∈ B, C^(r + 2*s) * ρ^s := sum_le_sum hcount
      _ = (B.card : ℝ) * (C^(r + 2*s) * ρ^s) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ C^(d+u i) * ρ^(u i) * (C^(r + 2*s) * ρ^s) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := multi_step_cost C ρ hd

/-- Equation (h:rows), in multiplicative form. The total dimension cost
is the dimension of W plus the total number of terms. -/
theorem Bound.multi [Fintype I] (h : Bound C m ρ) (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (W : Submodule ℚ (I → ℂ)) [Module.Finite ℚ W] (u : I → ℕ)
    (F : Finset (I → Multiset ℂ)) (hf : ∀ S ∈ F, (∀ i, (S i).card = u i) ∧ Rows m W S) :
    (F.card : ℝ) ≤ C^(finrank ℚ W + 2 * ∑ i, u i) * ρ^(∑ i, u i) :=
  h.selected hC hρ u univ W F
    (fun S hS => ⟨fun i _ => (hf S hS).1 i,(hf S hS).2⟩)
    (fun _ _ _ _ he => funext fun i => he i (mem_univ i))

/-- For a translate of W, adjoining its base point adds at most one
to the dimension. Empty rows are allowed in both estimates. -/
theorem Bound.multi_affine [Fintype I] (h : Bound C m ρ) (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (W : Submodule ℚ (I → ℂ)) [Module.Finite ℚ W] (β : I → ℂ) (u : I → ℕ)
    (F : Finset (I → Multiset ℂ)) (hf : ∀ S ∈ F, (∀ i, (S i).card = u i) ∧ RowsAt m W β S) :
    (F.card : ℝ) ≤ C^(finrank ℚ W + 1 + 2 * ∑ i, u i) * ρ^(∑ i, u i) := by
  refine (h.multi hC hρ (W ⊔ Submodule.span ℚ {β}) u F
    (fun S hS => ⟨(hf S hS).1,(hf S hS).2.linear⟩)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC
    (Nat.add_le_add_right (join_rank W β) _)) (pow_nonneg hρ _)

end Unity.RowSpace
end
