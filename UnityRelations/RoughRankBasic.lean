module

public import UnityRelations.CyclotomicSlice
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Squarefree

/-!
# Slicing a set of roots at one prime

After separating the p rows, the kernel of the sum map consists of
tuples with all coordinates equal. Projection to any row is therefore
injective on the kernel.
-/

@[expose] public section

noncomputable section
namespace Unity.RoughRank
open Finset Module Submodule Unity.CyclotomicSlice
open scoped Classical

def rank (S : Finset ℂ) := finrank ℚ (span ℚ (S : Set ℂ))

theorem rank_le_card (S : Finset ℂ) : rank S ≤ S.card :=
  finrank_span_finset_le_card (R := ℚ) S

variable {n p : ℕ} {S : Finset ℂ}

theorem rank_empty : rank ∅ = 0 := by simp [rank]

theorem rank_singleton {z : ℂ} (hz : z ≠ 0) : rank {z} = 1 := by
  have hs : (({z} : Finset ℂ) : Set ℂ) = ({z} : Set ℂ) := by
    ext x
    exact Finset.mem_singleton
  rw [rank, hs]
  exact finrank_span_singleton (K := ℚ) hz

theorem at_one (hr : ∀ z ∈ S, z ^ 1 = 1) : S = ∅ ∨ S = {1} := by
  rcases S.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · exact Or.inl h
  right
  have he (x : ℂ) (hx : x ∈ S) : x = 1 := by simpa using hr x hx
  ext x
  rw [mem_singleton]
  exact ⟨he x, fun h => (h.trans (he z hz).symm).symm ▸ hz⟩

private theorem split_set (D : Slice n p) (hr : ∀ z ∈ S, z ^ (n*p) = 1) :
    ∃ T : Fin p → Finset ℂ, (∀ i, ∀ z ∈ T i, z ^ n = 1) ∧
      (∀ i, ∀ z ∈ T i, D.u i * z ∈ S) ∧ ∑ i, (T i).card = S.card := by
  let data := fun z : S => D.e.symm ⟨z,hr z z.property⟩
  let digit := fun z : S => (data z).1
  let base := fun z : S => (data z).2.val
  let fiber := fun i => univ.filter (fun z : S => digit z = i)
  have he (z : S) : D.u (digit z) * base z = z.val := by
    rw [show D.u (digit z) * base z = _ from (D.coe_e (data z).1 (data z).2).symm]
    exact congrArg Subtype.val (D.e.apply_symm_apply ⟨z,hr z z.property⟩)
  refine ⟨fun i => (fiber i).image base, ?_,?_,?_⟩
  · intro i z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact (data w).2.property
  · intro i z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [← (mem_filter.mp hw).2, he]
    exact w.property
  · have hinj (i : Fin p) : Set.InjOn base (fiber i) := by
      intro x hx y hy hxy
      apply Subtype.ext
      rw [← he x, ← he y, (mem_filter.mp hx).2, (mem_filter.mp hy).2, hxy]
    simp only [fun i => card_image_of_injOn (hinj i)]
    have hc : (univ : Finset S).card = ∑ i, (fiber i).card :=
      card_eq_sum_card_fiberwise (f := digit) (s := univ) (t := univ)
        (fun x _ => mem_univ _)
    simpa using hc.symm

private theorem row_mem (hn : 0 < n) {T : Finset ℂ} (ht : ∀ z ∈ T, z^n = 1)
    {x : ℂ} (hx : x ∈ span ℚ (T : Set ℂ)) : x ∈ B n := by
  obtain ⟨c,_,rfl⟩ := Submodule.mem_span_finset.mp hx
  refine (B n).sum_mem fun z hz => ?_
  rw [Rat.smul_def]
  exact (B n).mul_mem (SubfieldClass.ratCast_mem _ _) (mem_B hn ⟨z,ht z hz⟩)

private theorem scaled_row_mem {T : Finset ℂ} {a : ℂ} (ht : ∀ z ∈ T, a*z ∈ S)
    {x : ℂ} (hx : x ∈ span ℚ (T : Set ℂ)) : a*x ∈ span ℚ (S : Set ℂ) := by
  obtain ⟨c,_,rfl⟩ := Submodule.mem_span_finset.mp hx
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun z hz => ?_
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (ht z hz))

private theorem split_rank (D : Slice n p) (hn : 0 < n) (hc : ¬p ∣ n)
    (T : Fin p → Finset ℂ) (ht : ∀ i, ∀ z ∈ T i, z^n = 1)
    (hs : ∀ i, ∀ z ∈ T i, D.u i * z ∈ S) (j : Fin p) :
    ∑ i, rank (T i) ≤ rank S + rank (T j) := by
  let V := fun i => span ℚ (T i : Set ℂ)
  let U := span ℚ (S : Set ℂ)
  let L : ((i : Fin p) → V i) →ₗ[ℚ] U :=
    { toFun := fun x => ⟨∑ i, D.u i * (x i).val, U.sum_mem
        fun i _ => scaled_row_mem (hs i) (x i).property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp only [Pi.add_apply,Submodule.coe_add,mul_add,sum_add_distrib]
      map_smul' := by
        intro a x
        apply Subtype.ext
        simp only [Pi.smul_apply,Submodule.coe_smul, RingHom.id_apply,
          mul_smul_comm, Finset.smul_sum] }
  let f : L.ker →ₗ[ℚ] V j :=
    (LinearMap.proj j : ((i : Fin p) → V i) →ₗ[ℚ] V j).domRestrict L.ker
  have he (x : L.ker) (i : Fin p) : (x.val i).val = (x.val j).val := by
    have hx : ∑ i, D.u i * (x.val i).val = 0 := congrArg Subtype.val x.property
    exact (D.sum_coprime hc (fun i => (x.val i).val)
      (fun i => row_mem hn (ht i) (x.val i).property)).mp hx i j
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact (he x i).trans ((congrArg (fun z : V j => z.val) h).trans (he y i).symm)
  have hu := LinearMap.finrank_le_finrank_of_injective hi
  have hl := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi_fintype ℚ (M := fun i => V i)] at hl
  exact hl.symm.le.trans (Nat.add_le_add (Submodule.finrank_le _) hu)

/-- Split a squarefree cyclotomic set into its p digit rows.
The rank bound holds after omitting any one of the rows. -/
theorem split (hn : 0 < n) (hp : p.Prime) (hc : ¬p ∣ n)
    (hr : ∀ z ∈ S, z ^ (n*p) = 1) :
    ∃ T : Fin p → Finset ℂ, (∀ i, ∀ z ∈ T i, z ^ n = 1) ∧
      (∑ i, (T i).card = S.card) ∧ ∀ j, ∑ i, rank (T i) ≤ rank S + rank (T j) := by
  let D := slice hn hp
  obtain ⟨T,ht,hs,he⟩ := split_set D hr
  exact ⟨T,ht,he,split_rank D hn hc T ht hs⟩

end Unity.RoughRank
end
