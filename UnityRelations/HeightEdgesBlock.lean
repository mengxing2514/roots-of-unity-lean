module

public import UnityRelations.HeightEdgesSupport

@[expose] public section

/-! The two distinguished coefficients differ by one. In a zero
subsum their contributions would have to agree, so both are absent. -/
noncomputable section
namespace Unity.HeightEdges
open Unity.CyclotomicSlice Finset
open scoped Classical

variable {m y j : ℕ} {S : Finset ℂ}

namespace Third
variable (T : Third m)

/-- Decompose the contribution of any subset by the three rows. -/
theorem subsum (a : ℤ) (b : ℂ → ℤ) (hS : ∀ x ∈ S, x^m = 1)
    {A : Finset ℂ} (hA : A ⊆ T.support S) :
    (∑ z ∈ A, (T.coeff a b z : ℂ) * z) =
      ((if 1 ∈ A then a+1 else 0 : ℤ) : ℂ) +
      T.w * (∑ x ∈ S with T.w*x ∈ A, (b x : ℂ)*x) +
      T.v * ((if T.v ∈ A then a else 0 : ℤ) : ℂ) := by
  let g (z : ℂ) := (T.coeff a b z : ℂ)*z
  have he : (∑ z ∈ A, g z) = ∑ z ∈ T.support S, if z ∈ A then g z else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hA]
  have hw : (∑ z ∈ S.image (fun x => T.w*x), if z ∈ A then g z else 0) =
      T.w * (∑ x ∈ S with T.w*x ∈ A, (b x : ℂ)*x) := by
    rw [sum_image (mul_right_injective₀ T.w_ne_zero).injOn,sum_filter,mul_sum]
    apply sum_congr rfl
    intro x hx
    simp only [g,T.coeff_middle a b (hS x hx)]
    split
    · rw [mul_left_comm]
    · rw [mul_zero]
  obtain ⟨ho,hv⟩ := T.separate hS
  change (∑ z ∈ A, g z) = _
  rw [he,support,sum_insert ho,sum_insert hv,hw]
  have he₁ : g 1 = ((a+1 : ℤ) : ℂ) := by simp [g,coeff]
  have he₂ : g T.v = T.v * (a : ℂ) := by simp [g,coeff,T.v_ne_one,mul_comm]
  rw [he₁,he₂]
  split_ifs <;> ring

theorem sum_one {a : ℤ} {b : ℂ → ℤ} (hS : ∀ x ∈ S, x^m = 1)
    (hs : (∑ x ∈ S, (b x : ℂ)*x) = (a : ℂ)) :
    (∑ z ∈ T.support S, (T.coeff a b z : ℂ)*z) = 1 := by
  have h₁ : 1 ∈ T.support S := mem_insert_self _ _
  have h₂ : T.v ∈ T.support S := mem_insert_of_mem (mem_insert_self _ _)
  have hfilter : S.filter (fun x => T.w*x ∈ T.support S) = S :=
    filter_true_of_mem fun x hx =>
      mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hx))
  rw [T.subsum a b hS (Finset.Subset.refl _),ite_eq_left h₁,ite_eq_left h₂,hfilter,hs,
    Int.cast_add,Int.cast_one]
  linear_combination (a : ℂ) * T.sum_zero

theorem free (hm : 0 < m) {a : ℤ} {b : ℂ → ℤ} (hS : ∀ x ∈ S, x^m = 1)
    (ha : 0 < a)
    (hfree : ∀ D ⊆ S, D.Nonempty → (∑ x ∈ D, (b x : ℂ)*x) ≠ 0)
    (A : Finset ℂ) (hA : A ⊆ T.support S) (hne : A.Nonempty) :
    (∑ z ∈ A, (T.coeff a b z : ℂ)*z) ≠ 0 := by
  intro hz
  rw [T.subsum a b hS hA] at hz
  let D := S.filter (fun x => T.w*x ∈ A)
  have hD : D ⊆ S := filter_subset _ _
  have hmem : (∑ x ∈ D, (b x : ℂ)*x) ∈ B m :=
    (B m).sum_mem fun x hx =>
      (B m).mul_mem ((B m).intCast_mem _) (mem_B hm ⟨x,hS x (hD hx)⟩)
  obtain ⟨hl,hr⟩ := (T.kernel _ _ _ ((B m).intCast_mem _) hmem ((B m).intCast_mem _)).mp hz
  have he : (if 1 ∈ A then a+1 else 0 : ℤ) = (if T.v ∈ A then a else 0 : ℤ) :=
    Int.cast_injective (α := ℂ) (hl.trans hr)
  have h₁ : 1 ∉ A := by
    intro ho
    rw [ite_eq_left ho] at he
    split at he <;> omega
  rw [ite_eq_right h₁] at he
  have h₂ : T.v ∉ A := by
    intro hv
    rw [ite_eq_left hv] at he
    omega
  rw [ite_eq_right h₁,Int.cast_zero] at hl
  refine hfree D hD ?_ hl.symm
  obtain ⟨z,hz'⟩ := hne
  have ht := hA hz'
  rcases mem_insert.mp ht with rfl | ht
  · exact (h₁ hz').elim
  rcases mem_insert.mp ht with rfl | ht
  · exact (h₂ hz').elim
  obtain ⟨x,hs,rfl⟩ := mem_image.mp ht
  exact ⟨x,mem_filter.mpr ⟨hs,hz'⟩⟩

theorem block (hm : 0 < m) (h : Edge m y S) (ho : 1 ∈ S) :
    Block m (y+1) (S.card+1) (T.support (S.erase 1)) := by
  obtain ⟨a,b,ha,ha',hb,hs,hfree⟩ := h.erase_one ho
  have hS : ∀ z ∈ S.erase 1, z ^ m = 1 := fun z hz => h.2.1 z (mem_erase.mp hz).2
  refine ⟨?_,T.support_mem hS,T.coeff a b,T.coeff_bounds hS ha ha' hb,
    T.sum_one hS hs,T.free hm hS ha hfree⟩
  rw [T.support_card hS,card_erase_of_mem ho]
  have := h.size hm
  omega

end Third
end Unity.HeightEdges
end
