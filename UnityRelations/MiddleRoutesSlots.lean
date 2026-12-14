module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset
open scoped Classical

variable {p : ℕ} {γ : Type}

private theorem singleton_sum {ι : Type} [Fintype ι] (g : ι → γ) :
    (∑ i, ({g i} : Multiset γ)) = (univ : Finset ι).val.map g := by
  rw [← Multiset.sum_map_singleton ((univ : Finset ι).val.map g), Multiset.map_map]
  rfl

theorem all_slots (M : Multiset γ) :
    (∑ x : M, ({x.fst} : Multiset γ)) = M := by
  rw [singleton_sum]
  exact Multiset.map_univ_coe M

/-- Destination j receives one entry for each slot labelled j. -/
def alloc (M : Multiset γ) (f : M → Fin p) (j : Fin p) : Multiset γ :=
  ∑ x : M, if f x = j then {x.fst} else 0

theorem alloc_total (M : Multiset γ) (f : M → Fin p) :
    ∑ j, alloc M f j = M := by
  unfold alloc
  rw [sum_comm]
  simp [all_slots]

/-- Repeated roots are matched by occurrences, with no order on equal copies. -/
theorem allocate (M : Multiset γ) (B : Fin p → Multiset γ) (h : ∑ j, B j = M) :
    ∃ f : M → Fin p, ∀ j, alloc M f j = B j := by
  let Z := Σ j, ↥(B j)
  let g (y : Z) := y.2.fst
  let a (x : M) := x.fst
  have hmap : (univ : Finset M).val.map a = (univ : Finset Z).val.map g := by
    rw [← singleton_sum g, Fintype.sum_sigma]
    simp only [g, all_slots, h]
    exact Multiset.map_univ_coe M
  have he (b : γ) : Fintype.card {x // a x = b} = Fintype.card {y // g y = b} := by
    have hh := congrArg (Multiset.count b) hmap
    simp only [Multiset.count_map, ← Finset.filter_val, Finset.card_val] at hh
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [eq_comm (a := b)] using hh
  let e := Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (he b)
  have hem (x : M) : g (e x) = x.fst :=
    Equiv.ofFiberEquiv_map (fun b => Fintype.equivOfCardEq (he b)) x
  refine ⟨fun x => (e x).1, fun j => ?_⟩
  calc
    _ = ∑ y : Z, if y.1 = j then ({g y} : Multiset γ) else 0 := by
      rw [← Equiv.sum_comp e]
      exact sum_congr rfl fun x _ => by rw [hem]
    _ = B j := by
      rw [Fintype.sum_sigma, sum_eq_single_of_mem j (mem_univ _)]
      · simpa only [g, ite_true] using all_slots (B j)
      · intro k _ hkj
        simp [hkj]

end Unity.MiddleRoutes
end
