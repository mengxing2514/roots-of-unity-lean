module

public import UnityRelations.RowSpaceDefs
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Multiset.Filter

/-!
# Extracting an independent row

Expand the actual nonzero total in a basis from the row and keep
only the support of the expansion. Remove one occurrence of each
selected root, leaving its original coefficient on the removed side.
The remaining total belongs to the span of the selected roots.
-/

@[expose] public section

noncomputable section
namespace Unity.RowSpace
open scoped Classical
open Finset
variable {m : ℕ} {W : Submodule ℚ ℂ} {S : Multiset ℂ}

theorem total_add (L T : Multiset (ℂ × ℚ)) : total (L + T) = total L + total T := by
  simp [total]

theorem total_mem_span (L : Multiset (ℂ × ℚ)) (U : Submodule ℚ ℂ)
    (h : ∀ p ∈ L, p.1 ∈ U) : total L ∈ U := by
  induction L using Multiset.induction_on with
  | empty => simp [total]
  | cons p L ih =>
    simp only [total,Multiset.map_cons,Multiset.sum_cons]
    exact U.add_mem (U.smul_mem _ (h p (Multiset.mem_cons_self ..)))
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

/-- Lift a submultiset through a map, keeping exactly the chosen
multiplicities and their complementary occurrences. -/
theorem split_map {α β : Type*} (f : α → β) {L : Multiset α} {s : Multiset β}
    (hs : s ≤ L.map f) : ∃ T R, L = T + R ∧ T.map f = s := by
  induction s using Multiset.induction_on generalizing L with
  | empty => exact ⟨0,L,by simp,by simp⟩
  | cons b s ih =>
    have hb : b ∈ L.map f := Multiset.mem_of_le hs (Multiset.mem_cons_self ..)
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨L',rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons,Multiset.cons_le_cons_iff] at hs
    obtain ⟨T,R,rfl,hT⟩ := ih hs
    exact ⟨a ::ₘ T,R,by simp,by simp [hT]⟩

/-- Keep the nonzero coordinates of a total in a basis drawn from the
given multiset. This step uses only linear algebra. -/
theorem independent_part {w : ℂ} (hw : w ∈ W) (h0 : w ≠ 0)
    (hs : ∀ z ∈ S, z ^ m = 1) (hspan : w ∈ Submodule.span ℚ (S.toFinset : Set ℂ)) :
    ∃ T : Finset ℂ, T.Nonempty ∧ T.val ≤ S ∧ IndependentRow m W T ∧
      w ∈ Submodule.span ℚ (T : Set ℂ) := by
  obtain ⟨B,hB,heq,hi⟩ := exists_linearIndependent ℚ (S.toFinset : Set ℂ)
  have hf := S.toFinset.finite_toSet.subset hB
  have hwB : w ∈ Submodule.span ℚ (hf.toFinset : Set ℂ) := by
    rw [hf.coe_toFinset,heq]
    exact hspan
  obtain ⟨c,_,hrep⟩ := Submodule.mem_span_finset.mp hwB
  let T := hf.toFinset.filter (fun z => c z ≠ 0)
  have hTB : (T : Set ℂ) ⊆ B :=
    fun z hz => hf.mem_toFinset.mp (mem_filter.mp hz).1
  have hTS : T.val ≤ S := by
    apply Finset.val_le_iff_val_subset.mpr
    intro z hz
    exact Multiset.mem_toFinset.mp (hB (hTB hz))
  have hsum : (∑ z ∈ T, c z • z) = w := by
    refine (Finset.sum_filter_of_ne ?_).trans hrep
    intro z _ hzc hz
    exact hzc (by rw [hz,zero_smul])
  have hnon : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hsum
    exact h0 hsum.symm
  have hi' : LinearIndepOn ℚ id B := hi
  refine ⟨T,hnon,hTS,⟨fun z hz => hs z (Multiset.mem_of_le hTS hz),
    hi'.mono hTB, c, fun z hz => (mem_filter.mp hz).2, hsum.symm ▸ hw⟩,?_⟩
  rw [← hsum]
  exact Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (Submodule.subset_span hz)

/-- One independent block and the smaller row left after removing it.
No generic choice of a target and no bound on the coefficients is used. -/
theorem Row.peel (hS : Row m W S) (hne : S ≠ 0) :
    ∃ T : Finset ℂ, T.Nonempty ∧ T.val ≤ S ∧ IndependentRow m W T ∧
      Row m (Submodule.span ℚ (T : Set ℂ)) (S - T.val) := by
  obtain ⟨hs,L,hmap,hw,hfree⟩ := hS
  have hL : L ≠ 0 := fun h => hne (by rw [← hmap,h,Multiset.map_zero])
  have hspan : total L ∈ Submodule.span ℚ (S.toFinset : Set ℂ) := by
    refine total_mem_span L _ fun p hp => Submodule.subset_span ?_
    exact Multiset.mem_toFinset.mpr (hmap ▸ Multiset.mem_map_of_mem Prod.fst hp)
  obtain ⟨T,hn,hTS,hind,ht⟩ :=
    independent_part hw (hfree L le_rfl hL) hs hspan
  refine ⟨T,hn,hTS,hind,fun z hz => hs z
    (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz),?_⟩
  obtain ⟨P,Q,hPQ,hP⟩ := split_map Prod.fst (L := L) (s := T.val) (hmap.symm ▸ hTS)
  have hq : Q ≤ L := hPQ.symm ▸ le_add_self
  refine ⟨Q,?_,?_,fun R hR => hfree R (hR.trans hq)⟩
  · rw [← hmap,hPQ,Multiset.map_add,hP,add_comm,add_tsub_cancel_right]
  · have hp : total P ∈ Submodule.span ℚ (T : Set ℂ) := by
      refine total_mem_span P _ fun p hmem => Submodule.subset_span ?_
      exact (show p.1 ∈ T.val from hP ▸ Multiset.mem_map_of_mem Prod.fst hmem)
    rw [hPQ,total_add] at ht
    exact (Submodule.add_mem_iff_right _ hp).mp ht

end Unity.RowSpace
end
