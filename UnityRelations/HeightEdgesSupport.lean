module

public import UnityRelations.HeightEdgesBasic
public import UnityRelations.HeightEdgesThird

@[expose] public section

/-! Delete the marked vertex and place the residual sum in the
middle of the three directions. The other two entries force target one. -/
noncomputable section
namespace Unity.HeightEdges
open Unity.CyclotomicSlice Finset
open scoped Classical

variable {m y j : ℕ} {S : Finset ℂ}

theorem Edge.erase_one (h : Edge m y S) (ho : 1 ∈ S) :
    ∃ (a : ℤ) (b : ℂ → ℤ), 0 < a ∧ a.natAbs ≤ y ∧
      (∀ x ∈ S.erase 1, b x ≠ 0 ∧ (b x).natAbs ≤ y) ∧
      (∑ x ∈ S.erase 1, (b x : ℂ) * x) = (a : ℂ) ∧
      ∀ A ⊆ S.erase 1, A.Nonempty → (∑ x ∈ A, (b x : ℂ) * x) ≠ 0 := by
  obtain ⟨_,_,b,hb,hz,hmin⟩ := h
  have he := sum_erase_add S (fun x => (b x : ℂ)*x) ho
  rw [hz,mul_one] at he
  have hfree (A : Finset ℂ) (ha : A ⊆ S.erase 1) (hne : A.Nonempty) :
      (∑ x ∈ A, (b x : ℂ)*x) ≠ 0 := by
    have hsub := Finset.ssubset_of_subset_of_ssubset ha (erase_ssubset ho)
    exact hmin A hsub.1 hne (Finset.ssubset_iff_subset_ne.mp hsub).2
  obtain ⟨hne,hle⟩ := hb 1 ho
  rcases lt_or_gt_of_ne hne with hn | hp
  · exact ⟨-b 1,b,neg_pos.mpr hn,by rwa [Int.natAbs_neg],
      fun x hx => hb x (mem_erase.mp hx).2,by rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left he,
      hfree⟩
  · refine ⟨b 1,fun x => -b x,hp,hle,?_,?_,?_⟩
    · intro x hx
      simpa only [neg_ne_zero,Int.natAbs_neg] using hb x (mem_erase.mp hx).2
    · rw [show (∑ x ∈ S.erase 1, ((-b x : ℤ) : ℂ)*x) =
          -(∑ x ∈ S.erase 1, (b x : ℂ)*x) by simp only [Int.cast_neg,neg_mul,sum_neg_distrib],
        eq_neg_of_add_eq_zero_left he,neg_neg]
    · intro A ha hne'
      simpa only [Int.cast_neg,neg_mul,sum_neg_distrib,neg_ne_zero] using hfree A ha hne'

namespace Third
variable (T : Third m)

def support (S : Finset ℂ) : Finset ℂ :=
  insert 1 (insert T.v (S.image (fun x => T.w*x)))

def coeff (a : ℤ) (b : ℂ → ℤ) (z : ℂ) : ℤ :=
  if z = 1 then a+1 else if z = T.v then a else b (z/T.w)

theorem coeff_middle (a : ℤ) (b : ℂ → ℤ) {x : ℂ} (hx : x^m = 1) :
    T.coeff a b (T.w*x) = b x := by
  obtain ⟨ho,hv⟩ := T.w_separate x hx
  rw [coeff,ite_eq_right ho,ite_eq_right hv,mul_div_cancel_left₀ _ T.w_ne_zero]

theorem separate (hS : ∀ x ∈ S, x^m = 1) :
    1 ∉ insert T.v (S.image (fun x => T.w*x)) ∧ T.v ∉ S.image (fun x => T.w*x) := by
  constructor
  · intro h
    rcases mem_insert.mp h with he|he
    · exact T.v_ne_one he.symm
    obtain ⟨x,hx,hx'⟩ := mem_image.mp he
    exact (T.w_separate x (hS x hx)).1 hx'
  · intro h
    obtain ⟨x,hx,hx'⟩ := mem_image.mp h
    exact (T.w_separate x (hS x hx)).2 hx'

theorem support_card (hS : ∀ x ∈ S, x^m = 1) : (T.support S).card = S.card + 2 := by
  obtain ⟨ho,hv⟩ := T.separate hS
  rw [support,card_insert_of_notMem ho,card_insert_of_notMem hv,
    card_image_of_injective _ (mul_right_injective₀ T.w_ne_zero)]

theorem support_mem (hS : ∀ x ∈ S, x^m = 1) : ∀ z ∈ T.support S, z ^ (3*m) = 1 := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact one_pow _
  rcases mem_insert.mp hz with rfl | hz
  · exact T.v_pow
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [mul_pow,T.w_pow,one_mul,Nat.mul_comm 3 m,pow_mul,hS x hx,one_pow]

theorem support_injective {R : Finset ℂ} (hS : ∀ x ∈ S, x^m = 1)
    (hR : ∀ x ∈ R, x^m = 1) (he : T.support S = T.support R) : S = R := by
  have hrecover (X : Finset ℂ) (hX : ∀ x ∈ X, x^m = 1) :
      ((T.support X).erase 1).erase T.v = X.image (fun x => T.w*x) := by
    obtain ⟨ho,hv⟩ := T.separate hX
    rw [support,erase_insert ho,erase_insert hv]
  apply Finset.image_injective (mul_right_injective₀ T.w_ne_zero)
  rw [← hrecover S hS,he,hrecover R hR]

theorem coeff_bounds {a : ℤ} {b : ℂ → ℤ} (hS : ∀ x ∈ S, x^m = 1)
    (ha : 0 < a) (ha' : a.natAbs ≤ y) (hb : ∀ x ∈ S, b x ≠ 0 ∧ (b x).natAbs ≤ y) :
    ∀ z ∈ T.support S, T.coeff a b z ≠ 0 ∧ (T.coeff a b z).natAbs ≤ y+1 := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · simp only [coeff,ite_true]
    omega
  rcases mem_insert.mp hz with rfl | hz
  · simp only [coeff,ite_eq_right T.v_ne_one,ite_true]
    omega
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [T.coeff_middle a b (hS x hx)]
  exact ⟨(hb x hx).1,Nat.le_succ_of_le (hb x hx).2⟩

end Third
end Unity.HeightEdges
end
