import UniformCount.DenseDefs
import UnityRelations.CyclotomicSlice

/-! Extending a dissociated set to a prime multiple of its order. -/

noncomputable section
open Finset Unity.CyclotomicSlice
open scoped Classical

namespace UniformCount.Dense

variable {n p : ℕ} (D : Slice n p) (S : Finset (R n)) (J : Finset (Fin p))

private def lifted : Finset (R (n * p)) := (J ×ˢ S).map D.e.toEmbedding

private theorem mem_lifted (i : Fin p) (x : R n) :
    D.e (i,x) ∈ lifted D S J ↔ i ∈ J ∧ x ∈ S := by
  change D.e.toEmbedding (i,x) ∈ (J ×ˢ S).map D.e.toEmbedding ↔ _
  rw [mem_map', mem_product]

private def row (A : Finset (R (n * p))) (i : Fin p) : Finset (R n) :=
  S.filter (fun x => D.e (i,x) ∈ A)

private theorem sum_rows {A : Finset (R (n * p))} (hA : A ⊆ lifted D S J) :
    (∑ x ∈ A, x.val) = ∑ i, D.u i * ∑ x ∈ row D S A i, x.val := by
  have hsub : A ⊆ lifted D S univ := by
    intro y hy
    obtain ⟨⟨i, x⟩, rfl⟩ := D.e.surjective y
    exact (mem_lifted D S univ i x).mpr ⟨mem_univ _, ((mem_lifted D S J i x).mp (hA hy)).2⟩
  have he : (lifted D S univ).filter (fun x => x ∈ A) = A := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hsub hx))
  calc
    _ = ∑ x ∈ lifted D S univ, if x ∈ A then x.val else 0 := by rw [← sum_filter, he]
    _ = _ := by
      rw [lifted, sum_map, sum_product]
      apply sum_congr rfl
      intro i _
      rw [row, mul_sum, sum_filter]
      simp only [Equiv.toEmbedding_apply, D.coe_e]

private theorem row_empty {A : Finset (R (n * p))} (hA : A ⊆ lifted D S J)
    {i : Fin p} (hi : i ∉ J) : row D S A i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact hi ((mem_lifted D S J i x).mp (hA (mem_filter.mp hx).2)).1

private theorem subset_of_rows {A B' : Finset (R (n * p))} (hA : A ⊆ lifted D S J)
    (he : ∀ i, row D S A i = row D S B' i) : A ⊆ B' := by
  intro y hy
  obtain ⟨⟨i, x⟩, rfl⟩ := D.e.surjective y
  have hx := ((mem_lifted D S J i x).mp (hA hy)).2
  have hr : x ∈ row D S A i := mem_filter.mpr ⟨hx, hy⟩
  rw [he i] at hr
  exact (mem_filter.mp hr).2

/-- A repeated prime gives independent rows. For a new prime the only
relation forces all row sums to agree, so an omitted row forces them to vanish. -/
private theorem lifted_independent (hn : 0 < n)
    (hS : IndependentSums S (fun x => x.val)) (hJ : p ∣ n ∨ ∃ i, i ∉ J) :
    IndependentSums (lifted D S J) (fun x => x.val) := by
  intro A B' hA hB heq
  let y : Fin p → ℂ := fun i =>
    (∑ x ∈ row D S A i, x.val) - (∑ x ∈ row D S B' i, x.val)
  have hy (i : Fin p) : y i ∈ B n :=
    (B n).sub_mem ((B n).sum_mem fun x _ => mem_B hn x)
      ((B n).sum_mem fun x _ => mem_B hn x)
  have hz : (∑ i, D.u i * y i) = 0 := by
    simp only [y, mul_sub, sum_sub_distrib]
    rw [← sum_rows D S J hA, ← sum_rows D S J hB, heq, sub_self]
  have hzero (i : Fin p) : y i = 0 := by
    by_cases hd : p ∣ n
    · exact (D.sum_dvd hd y hy).mp hz i
    obtain ⟨j, hj⟩ := hJ.resolve_left hd
    rw [(D.sum_coprime hd y hy).mp hz i j]
    simp only [y, row_empty D S J hA hj, row_empty D S J hB hj, sum_empty, sub_self]
  have hrow (i : Fin p) : row D S A i = row D S B' i :=
    hS _ _ (filter_subset _ _) (filter_subset _ _) (sub_eq_zero.mp (hzero i))
  exact Subset.antisymm (subset_of_rows D S J hA hrow)
    (subset_of_rows D S J hB fun i => (hrow i).symm)

/-- Omitting one of the p rows always works. -/
theorem lift_omit_one (hn : 0 < n) (hp : p.Prime)
    (hS : IndependentSums S (fun x => x.val)) :
    ∃ T : Finset (R (n * p)), T.card = S.card * (p - 1) ∧
      IndependentSums T (fun x => x.val) := by
  let i : Fin p := ⟨0, hp.pos⟩
  let U := univ.erase i
  refine ⟨lifted (slice hn hp) S U, ?_, lifted_independent (slice hn hp) S U hn hS
    (Or.inr ⟨i, notMem_erase _ _⟩)⟩
  rw [lifted, card_map, card_product, Nat.mul_comm]
  simp [U]

/-- A repeated prime allows all p rows, with no loss of density. -/
theorem lift_repeated {Q : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (h : DenseAt n Q) : DenseAt (n * p) Q := by
  obtain ⟨A, hcard, hA⟩ := h
  refine ⟨lifted (slice hn hp) A univ, ?_,
    lifted_independent (slice hn hp) A univ hn hA (Or.inl hd)⟩
  rw [lifted, card_map, card_product, card_univ, Fintype.card_fin, mul_assoc, Nat.mul_comm n p]
  exact Nat.mul_le_mul_left p hcard

end UniformCount.Dense
