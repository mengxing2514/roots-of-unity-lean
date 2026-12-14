module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! An approximate extremal argument on a bounded-rank lattice. One does not
need the existence of a minimum or a lattice reduction algorithm: choose the
largest rank in which the infimum can be approached and then use a strict
gap on all larger ranks. -/

namespace Unity.ExtremalSubmodular

open Set Finset

variable {A : Type*} (f : A → ℝ) (r : A → ℕ)

def approximates (k : ℕ) (c : ℝ) : Prop :=
  ∀ e > 0, ∃ x, r x = k ∧ f x < c + e

private theorem complement_uniform (c : ℝ) (J : Finset ℕ)
    (hJ : ∀ k ∈ J, ¬ approximates f r k c) :
    ∃ e > 0, ∀ x, r x ∈ J → c + e ≤ f x := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert k J hk ih =>
    obtain ⟨e, he, hb⟩ := ih (fun j hj => hJ j (mem_insert_of_mem hj))
    have H := hJ k (mem_insert_self _ _)
    unfold approximates at H
    push Not at H
    obtain ⟨d, hd, hD⟩ := H
    refine ⟨min e d, lt_min he hd, fun x hx => ?_⟩
    rcases mem_insert.mp hx with hx | hx
    · exact (add_le_add_right (min_le_right e d) c).trans (hD x hx)
    · exact (add_le_add_right (min_le_left e d) c).trans (hb x hx)

variable [Lattice A]

/-- Given a point with negative value, there is a negative point whose
composition with any symmetry of the same rank cannot leave its down-set.
It is enough that the transformed point has equal rank and no larger cost. -/
theorem exists_locally_maximal_near_inf {N : ℕ} (hr : ∀ x, r x ≤ N)
    (hrt : ∀ {x y}, x < y → r x < r y)
    (hm : ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y)
    (hbounded : BddBelow (Set.range f)) (hneg : ∃ x, f x < 0) :
    ∃ x, f x < 0 ∧ ∀ y, r y = r x → f y ≤ f x → y ≤ x := by
  classical
  obtain ⟨a, ha⟩ := hneg
  let c : ℝ := sInf (Set.range f)
  have lower (x : A) : c ≤ f x := csInf_le hbounded ⟨x, rfl⟩
  have hc : c < 0 := (lower a).trans_lt ha
  have close (e : ℝ) (he : 0 < e) : ∃ x, f x < c + e := by
    obtain ⟨v, ⟨x, rfl⟩, hv⟩ := exists_lt_of_csInf_lt (s := Set.range f) ⟨f a, ⟨a,rfl⟩⟩
      (show c < c + e by linarith)
    exact ⟨x,hv⟩
  let S := (range (N + 1)).filter (fun k => approximates f r k c)
  have hS : S.Nonempty := by
    by_contra hs
    have hbad (k : ℕ) (hk : k ∈ range (N + 1)) : ¬ approximates f r k c :=
      fun h => hs ⟨k, mem_filter.mpr ⟨hk,h⟩⟩
    obtain ⟨e, he, hub⟩ := complement_uniform f r c _ hbad
    obtain ⟨x,hx⟩ := close e he
    exact hx.not_ge (hub x (mem_range.mpr (Nat.lt_succ_of_le (hr x))))
  let k := S.max' hS
  have hkS : k ∈ S := max'_mem _ _
  have hk : approximates f r k c := (mem_filter.mp hkS).2
  let J := (range (N + 1)).filter (fun j => k < j)
  have badj (j : ℕ) (hj : j ∈ J) : ¬ approximates f r j c := by
    intro h
    exact (mem_filter.mp hj).2.not_ge (le_max' _ _ (mem_filter.mpr ⟨(mem_filter.mp hj).1,h⟩))
  obtain ⟨d, hd, hgap⟩ := complement_uniform f r c J badj
  let e := min (d / 3) (-c / 2)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  obtain ⟨x, hx, hnear⟩ := hk e he
  refine ⟨x, by linarith [min_le_right (d / 3) (-c / 2)], ?_⟩
  intro y hy hv
  by_contra hout
  have hs : x < x ⊔ y := lt_of_le_of_ne le_sup_left (fun h => hout (h.symm ▸ (le_sup_right : y ≤ x ⊔ y)))
  have hrk : r (x ⊔ y) ∈ J := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hr _)), hx ▸ hrt hs⟩
  have ha' := lower (x ⊓ y)
  have hb' := hgap _ hrk
  have hsub := hm x y
  linarith [min_le_left (d / 3) (-c / 2)]

end Unity.ExtremalSubmodular
