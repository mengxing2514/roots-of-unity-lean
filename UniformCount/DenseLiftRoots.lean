import UniformCount.DenseLift

/-! Transfer the complex-subtype representation of a root to Mathlib's
multiplicative group of roots, preserving complex coordinates and cardinality. -/

noncomputable section
open Finset Unity.CyclotomicSlice
open scoped Classical

namespace UniformCount.Dense

def rootGroupEquiv (m : ℕ) [NeZero m] : R m ≃ rootsOfUnity m ℂ where
  toFun x := rootsOfUnity.mkOfPowEq x.val x.property
  invFun y := ⟨y.val, (mem_rootsOfUnity' m y.val).mp y.property⟩
  left_inv x := Subtype.ext (rootsOfUnity.coe_mkOfPowEq x.property)
  right_inv y := rootsOfUnity.coe_injective (rootsOfUnity.coe_mkOfPowEq
    ((mem_rootsOfUnity' m y.val).mp y.property))

theorem grid_natCard (n : ℕ) [NeZero n] : Nat.card (R n) = n := by
  rw [Nat.card_congr (rootGroupEquiv n), Complex.card_rootsOfUnity]

theorem grid_card (n : ℕ) [NeZero n] [Fintype (R n)] : Fintype.card (R n) = n := by
  rw [← Nat.card_eq_fintype_card, grid_natCard]

theorem DenseAt.to_roots {m Q : ℕ} [NeZero m] (h : DenseAt m Q) :
    ∃ S : Finset (rootsOfUnity m ℂ), m ≤ S.card * Q ∧
      IndependentSums S (fun z => (z.val : ℂ)) := by
  obtain ⟨A, hcard, hind⟩ := h
  let e := rootGroupEquiv m
  refine ⟨A.map e.toEmbedding, by rwa [card_map], ?_⟩
  have hsub {U : Finset (rootsOfUnity m ℂ)} (hU : U ⊆ A.map e.toEmbedding) :
      U.map e.symm.toEmbedding ⊆ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_map.mp (hU hy)
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hz
  intro U V hU hV hu
  apply map_injective e.symm.toEmbedding
  apply hind _ _ (hsub hU) (hsub hV)
  rw [sum_map, sum_map]
  exact hu

end UniformCount.Dense
