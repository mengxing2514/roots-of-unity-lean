module

public import UnityRelations.LeafBookBatch
public import UnityRelations.MiddleRoutesDefs
public import UnityRelations.MiddleRoutesChoose
public import Mathlib.Data.Fintype.BigOperators

/-! # Fixing all row sizes in the base case of the middle recursion -/

@[expose] public section
noncomputable section
namespace Unity.MiddleBase
open Unity.MiddleRoutes Unity.MiddleScan Unity.LeafBook Finset Real
open scoped Classical

variable {α τ : Type} [Fintype τ] {H m d : ℕ}

private theorem count_vectors (E : τ → Multiset ℂ) :
    (∑ _ : (∀ i, Fin ((E i).card+1)), exp (-(0 : ℝ))) ≤ exp (mass E) := by
  simp only [neg_zero, exp_zero, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_pi, Fintype.card_fin, mass, Nat.cast_prod, Nat.cast_sum, Nat.cast_add,
    Nat.cast_one, exp_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => add_one_le_exp _)

/-- Empty slots in the supplied multisets are allowed. Choosing the
actual lengths costs at most one unit per supplied slot. -/
theorem select (U : Batch α H) (E : τ → Multiset ℂ) (L : α → τ → Row)
    (h : ∀ x ∈ U.s, ∀ i, projected m d (L x i) ≤ E i) :
    ∃ T ⊆ U.s, T.Nonempty ∧ ∃ w : τ → ℕ,
      (∀ x ∈ T, ∀ i, (L x i).card = w i) ∧ log U.s.card ≤ log T.card + mass E := by
  let sizes (x : α) (i : τ) : Fin ((E i).card+1) :=
    ⟨min (L x i).card (E i).card, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have he (x : α) (hx : x ∈ U.s) (i : τ) : (sizes x i).val = (L x i).card := by
    have hb : (L x i).card ≤ (E i).card := by
      simpa only [projected, Multiset.card_map] using Multiset.card_le_card (h x hx i)
    exact min_eq_left hb
  obtain ⟨T, ht, hn, hs⟩ := choose_exp U.s U.ne sizes (fun _ => 0) (mass E) (count_vectors E)
  obtain ⟨z, hz⟩ := hn
  refine ⟨T, ht, ⟨z,hz⟩, fun i => (sizes z i).val, ?_, ?_⟩
  · intro x hx i
    exact (he x (ht hx) i).symm.trans (congrArg Fin.val (congrFun (hs z hz x hx).1 i))
  · simpa only [add_zero] using (hs z hz z hz).2

end Unity.MiddleBase
end
