module

public import UnityRelations.WordDefs
public import UnityRelations.CyclotomicSliceDefs
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Algebra.BigOperators.Ring.Multiset

@[expose] public section

/-!
# Splitting a multiset of roots into its prime rows

The inverse of the slice equivalence selects the row and the reduced root of
each occurrence. Both directions preserve multiplicities.
-/

namespace Unity.Words

open Unity.CyclotomicSlice
open scoped Classical

noncomputable section

variable {n p : ℕ}

/-- A single occurrence contributes to its own row only. -/
def rowEntry (S : Slice n p) (i : Fin p) (z : ℂ) : Option ℂ :=
  if h : z ^ (n * p) = 1 then
    let a := S.e.symm ⟨z, h⟩
    if a.1 = i then some (a.2 : ℂ) else none
  else none

def rows (S : Slice n p) (s : Multiset ℂ) (i : Fin p) : Multiset ℂ :=
  s.filterMap (rowEntry S i)

def joinRows (S : Slice n p) (r : Fin p → Multiset ℂ) : Multiset ℂ :=
  ∑ i, (r i).map (fun x => S.u i * x)

private theorem decompose (S : Slice n p) {z : ℂ} (hz : z ^ (n * p) = 1) :
    ∃ j : Fin p, ∃ x : ℂ, x ^ n = 1 ∧ z = S.u j * x := by
  obtain ⟨⟨j, x⟩, h⟩ := S.e.surjective ⟨z, hz⟩
  refine ⟨j, x, x.property, ?_⟩
  exact (congrArg Subtype.val h).symm.trans (S.coe_e j x)

private theorem rowEntry_mul (S : Slice n p) {x : ℂ} (hx : x ^ n = 1) (i j : Fin p) :
    rowEntry S i (S.u j * x) = if j = i then some x else none := by
  let y : R n := ⟨x, hx⟩
  have h : (S.e (j, y) : ℂ) = S.u j * x := S.coe_e j y
  rw [← h]
  unfold rowEntry
  rw [dite_eq_left (S.e (j, y)).property]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  rfl

theorem rows_on (S : Slice n p) {s : Multiset ℂ} (hs : OnRoots (n * p) s)
    (i : Fin p) : OnRoots n (rows S s i) := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := (Multiset.mem_filterMap _ _).mp hy
  obtain ⟨j, x, hx, rfl⟩ := decompose S (hs z hz)
  rw [rowEntry_mul S hx] at hzy
  split at hzy
  · exact Option.some.inj hzy ▸ hx
  · contradiction

theorem joinRows_on (S : Slice n p) {r : Fin p → Multiset ℂ}
    (hr : ∀ i, OnRoots n (r i)) : OnRoots (n * p) (joinRows S r) := by
  intro z hz
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hi
  have h := (S.e (i, ⟨x, hr i x hx⟩)).property
  rw [S.coe_e] at h
  exact h

theorem rows_add (S : Slice n p) (s t : Multiset ℂ) :
    rows S (s + t) = rows S s + rows S t := by
  funext i
  exact Multiset.filterMap_add _ _ _

theorem joinRows_add (S : Slice n p) (r t : Fin p → Multiset ℂ) :
    joinRows S (r + t) = joinRows S r + joinRows S t := by
  simp only [joinRows, Pi.add_apply, Multiset.map_add, Finset.sum_add_distrib]

private theorem rows_single (S : Slice n p) {x : ℂ} (hx : x ^ n = 1) (i j : Fin p) :
    rows S {S.u j * x} i = if j = i then {x} else 0 := by
  change Multiset.filterMap (rowEntry S i) (S.u j * x ::ₘ 0) = _
  rw [Multiset.filterMap_cons, rowEntry_mul S hx]
  split <;> simp

private theorem joinRows_single (S : Slice n p) {z : ℂ} (hz : z ^ (n * p) = 1) :
    joinRows S (rows S {z}) = {z} := by
  obtain ⟨j, x, hx, rfl⟩ := decompose S hz
  unfold joinRows
  rw [Finset.sum_eq_single j]
  · simp [rows_single S hx]
  · intro i _ hne
    simp [rows_single S hx, Ne.symm hne]
  · simp

/-- Reconstruct every occurrence, including repeated roots. -/
theorem joinRows_rows (S : Slice n p) {s : Multiset ℂ} (hs : OnRoots (n * p) s) :
    joinRows S (rows S s) = s := by
  induction s using Multiset.induction_on with
  | empty => simp [joinRows, rows]
  | cons z s ih =>
    have hz := hs z (by simp)
    have htail : OnRoots (n * p) s := fun x hx => hs x (by simp [hx])
    rw [← Multiset.singleton_add, rows_add, joinRows_add, joinRows_single S hz, ih htail]

private theorem rows_map_mul (S : Slice n p) {s : Multiset ℂ} (hs : OnRoots n s)
    (i j : Fin p) :
    rows S (s.map (fun x => S.u j * x)) i = if j = i then s else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [rows]
  | cons x s ih =>
    have hx := hs x (by simp)
    have htail : OnRoots n s := fun y hy => hs y (by simp [hy])
    rw [Multiset.map_cons, ← Multiset.singleton_add, rows_add, Pi.add_apply,
      rows_single S hx, ih htail]
    split <;> simp

/-- Any family of reduced root multisets is represented by its joined word. -/
theorem rows_joinRows (S : Slice n p) {r : Fin p → Multiset ℂ}
    (hr : ∀ i, OnRoots n (r i)) : rows S (joinRows S r) = r := by
  funext i
  let f : Multiset ℂ →+ Multiset ℂ :=
    { toFun := fun s => rows S s i
      map_zero' := Multiset.filterMap_zero _
      map_add' := fun _ _ => Multiset.filterMap_add _ _ _ }
  change f (∑ j, (r j).map (fun x => S.u j * x)) = r i
  rw [map_sum, Finset.sum_eq_single i]
  · exact (rows_map_mul S (hr i) i i).trans (ite_eq_left rfl)
  · intro j _ hne
    exact (rows_map_mul S (hr j) i j).trans (ite_eq_right hne)
  · simp

theorem rows_inj (S : Slice n p) {s t : Multiset ℂ} (hs : OnRoots (n * p) s)
    (ht : OnRoots (n * p) t) (h : rows S s = rows S t) : s = t := by
  calc
    s = joinRows S (rows S s) := (joinRows_rows S hs).symm
    _ = joinRows S (rows S t) := congrArg (joinRows S) h
    _ = t := joinRows_rows S ht

private theorem sum_mul (u : ℂ) (s : Multiset ℂ) :
    (s.map (fun x => u * x)).sum = u * s.sum := by
  simpa using (Multiset.sum_map_mul_left (a := u) (s := s) (f := id))

theorem joinRows_sum (S : Slice n p) (r : Fin p → Multiset ℂ) :
    (joinRows S r).sum = ∑ i, S.u i * (r i).sum := by
  simp only [joinRows, Multiset.sum_sum, sum_mul]

theorem joinRows_card (S : Slice n p) (r : Fin p → Multiset ℂ) :
    (joinRows S r).card = ∑ i, (r i).card := by
  simp only [joinRows, Multiset.card_sum, Multiset.card_map]

theorem rows_sum (S : Slice n p) {s : Multiset ℂ} (hs : OnRoots (n * p) s) :
    s.sum = ∑ i, S.u i * (rows S s i).sum := by
  simpa only [joinRows_rows S hs] using joinRows_sum S (rows S s)

theorem rows_card (S : Slice n p) {s : Multiset ℂ} (hs : OnRoots (n * p) s) :
    s.card = ∑ i, (rows S s i).card := by
  simpa only [joinRows_rows S hs] using joinRows_card S (rows S s)

theorem rows_free (S : Slice n p) {s : Multiset ℂ} (hs : OnRoots (n * p) s)
    (hf : Free s) (i : Fin p) : Free (rows S s i) := by
  intro a ha hne hsum
  let f := fun j => (rows S s j).map (fun x => S.u j * x)
  have hrow : f i ≤ s := by
    apply Multiset.le_iff_exists_add.mpr
    refine ⟨∑ j ∈ Finset.univ.erase i, f j, ?_⟩
    exact (joinRows_rows S hs).symm.trans
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
  have hle : a.map (fun x => S.u i * x) ≤ s := (Multiset.map_le_map ha).trans hrow
  apply hf _ hle (fun h => hne (Multiset.map_eq_zero.mp h))
  rw [sum_mul, hsum, mul_zero]

end

end Unity.Words
