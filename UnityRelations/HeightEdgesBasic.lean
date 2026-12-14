module

public import UnityRelations.HeightEdgesDefs
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Minimal integer relations on a finite set of m-th roots of unity. -/
noncomputable section
namespace Unity.HeightEdges
open Finset Polynomial
open scoped Classical

def roots (m : ℕ) : Finset ℂ := nthRootsFinset m (1 : ℂ)

def Edge (m y : ℕ) (S : Finset ℂ) : Prop :=
  S.Nonempty ∧ (∀ z ∈ S, z ^ m = 1) ∧
    ∃ b : ℂ → ℤ, (∀ z ∈ S, b z ≠ 0 ∧ (b z).natAbs ≤ y) ∧
      (∑ z ∈ S, (b z : ℂ) * z) = 0 ∧
      ∀ A ⊆ S, A.Nonempty → A ≠ S → (∑ z ∈ A, (b z : ℂ) * z) ≠ 0

variable {m y j : ℕ} {S : Finset ℂ} {v : ℂ}

theorem roots_card (hm : 0 < m) : (roots m).card = m :=
  (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset

theorem mem_roots (hm : 0 < m) : v ∈ roots m ↔ v ^ m = 1 :=
  mem_nthRootsFinset hm _

theorem Edge.size (h : Edge m y S) (hm : 0 < m) : 2 ≤ S.card := by
  obtain ⟨hne,hr,b,hb,hz,_⟩ := h
  have hp := card_pos.mpr hne
  by_contra! h
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have hx : RootColour.IsRoot z := ⟨m,hm,hr z (mem_singleton_self _)⟩
  rw [sum_singleton] at hz
  exact mul_ne_zero (Int.cast_ne_zero.mpr (hb z (mem_singleton_self _)).1) hx.ne_zero hz

theorem Edge.subset (h : Edge m y S) (hm : 0 < m) : S ⊆ roots m :=
  fun z hz => (mem_roots hm).mpr (h.2.1 z hz)

theorem extract_edge (b : ℂ → ℤ) (hne : S.Nonempty) (hr : ∀ z ∈ S, z ^ m = 1)
    (hb : ∀ z ∈ S, b z ≠ 0 ∧ (b z).natAbs ≤ y)
    (hz : (∑ z ∈ S, (b z : ℂ) * z) = 0) : ∃ e ⊆ S, Edge m y e := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ A ⊂ S, A.Nonempty ∧ (∑ z ∈ A, (b z : ℂ) * z) = 0
    · obtain ⟨A,hA,he,hs⟩ := h
      obtain ⟨e,he',hh⟩ := ih A hA he (fun z h => hr z (hA.1 h)) (fun z h => hb z (hA.1 h)) hs
      exact ⟨e,he'.trans hA.1,hh⟩
    · exact ⟨S,Subset.refl _,hne,hr,b,hb,hz,
        fun A hA he hn hs => h ⟨A,Finset.ssubset_iff_subset_ne.mpr ⟨hA,hn⟩,he,hs⟩⟩

/-- A collision of the digit sums would produce a minimal edge
inside the same colour class. -/
theorem sums_injective (hr : ∀ z ∈ S, z ^ m = 1) (h : ∀ e ⊆ S, ¬Edge m y e) :
    Function.Injective (fun a : (z : S) → Fin (y+1) =>
      ∑ z : S, ((a z).val : ℂ) * (z : ℂ)) := by
  intro a c he
  let b (z : ℂ) : ℤ := if hz : z ∈ S then ((a ⟨z,hz⟩).val : ℤ) - (c ⟨z,hz⟩).val else 0
  have hval (z : S) : b z = ((a z).val : ℤ) - (c z).val := by
    simp only [b,dite_eq_left z.property]
  have hsum : (∑ z ∈ S, (b z : ℂ) * z) = 0 := by
    rw [← sum_coe_sort S (fun z => (b z : ℂ) * z)]
    simp only [hval,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr he
  let T := S.filter (fun z => b z ≠ 0)
  have hT : T ⊆ S := filter_subset _ _
  have hzero : (∑ z ∈ T, (b z : ℂ) * z) = 0 := by
    refine (sum_subset hT ?_).trans hsum
    intro z hz hn
    have hh : b z = 0 := Classical.byContradiction fun h' => hn (mem_filter.mpr ⟨hz,h'⟩)
    rw [hh,Int.cast_zero,zero_mul]

  have hb (z : ℂ) (hz : z ∈ T) : b z ≠ 0 ∧ (b z).natAbs ≤ y := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hz
    refine ⟨hn,?_⟩
    have hza := (a ⟨z,hs⟩).isLt
    have hzc := (c ⟨z,hs⟩).isLt
    rw [show b z = ((a ⟨z,hs⟩).val : ℤ) - (c ⟨z,hs⟩).val from hval ⟨z,hs⟩]
    omega
  funext z
  apply Fin.ext
  by_contra hn
  have hn' : b z ≠ 0 := by rw [hval]; omega
  obtain ⟨e,he',hedge⟩ := extract_edge b ⟨z,mem_filter.mpr ⟨z.property,hn'⟩⟩
    (fun x hx => hr x (hT hx)) hb hzero
  exact h e (he'.trans hT) hedge

end Unity.HeightEdges
end
