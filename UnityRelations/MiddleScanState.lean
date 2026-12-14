module

public import UnityRelations.MiddleScanPair

/-! The scan invariant after the first n rows. The current reference
is included in T until its next use. Charging (j-1) copies of each
transferred term yields both bounds on B. -/

@[expose] public section

noncomputable section
namespace Unity.MiddleScan
open Finset Function
open scoped Classical

variable {p : ℕ} [NeZero p]

def charge (B : Fin p → Row) : ℕ := ∑ j, (j.val - 1) * (B j).card

structure Stage (X : Fin p → Row) (n : ℕ) where
  A : Fin p → Row
  B : Fin p → Row
  T : Fin p → Row
  e : Fin p → Fin p
  ref : Fin p
  ref_lt : ref.val < n
  A_zero : A 0 = 0
  B_zero : B 0 = 0
  outside : ∀ i, n ≤ i.val → A i = 0 ∧ B i = 0 ∧ T i = 0
  earlier : ∀ j, 0 < j → e j < j
  split : ∀ i, (if i.val < n then X i else 0) =
    T i + A i + ∑ j, if e j = i then B j else 0
  child_ok : ∀ j, NoZero (child (A j) (B j))
  difference : ∀ j, j.val < n → value (X j) - value (X 0) =
    value (child (A j) (B j)) - ∑ i ∈ univ.filter (fun i => i < j), value (B i)
  reference : value (T ref) + ∑ j, value (B j) = value (X 0)
  count : (∑ j, (B j).card) + (T ref).card ≤ (X 0).card
  budget : charge B + n * (T ref).card ≤ retiredSize T

theorem start (X : Fin p → Row) : Nonempty (Stage X 1) := by
  have hz : (0 : Fin p).val = 0 := rfl
  let T := fun i : Fin p => if i = 0 then X 0 else (0 : Row)
  have hT : retiredSize T = (X 0).card := by
    unfold retiredSize
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [T]
    · intro i _ hi
      simp [T,hi]
  refine ⟨⟨fun _ => 0,fun _ => 0,T,fun _ => 0,0,by simp,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    have hne : i ≠ 0 := by omega
    simp [T,hne]
  · exact fun _ h => h
  · intro i
    by_cases h : i = 0
    · subst i
      simp [T]
    · have hi : ¬ i.val < 1 := by omega
      simp [T,h,hi]
  · intro j
    simp [child]
  · intro j hj
    have he : j = 0 := by omega
    simp [he]
  · simp [T]
  · simp [T]
  · simp [charge,T,hT]

omit [NeZero p] in
theorem sum_change {M : Type*} [AddCommMonoid M] (j : Fin p) {f g : Fin p → M}
    (h : ∀ i, i ≠ j → g i = f i) : (∑ i, g i) + f j = (∑ i, f i) + g j := by
  have he : ∑ i ∈ univ.erase j, g i = ∑ i ∈ univ.erase j, f i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  rw [← sum_erase_add _ g (mem_univ j),← sum_erase_add _ f (mem_univ j),he,add_right_comm]

omit [NeZero p] in
theorem sum_new {M : Type*} [AddCommMonoid M] (j : Fin p) {f g : Fin p → M}
    (h : ∀ i, i ≠ j → g i = f i) (h0 : f j = 0) : (∑ i, g i) = (∑ i, f i) + g j := by
  simpa only [h0,add_zero] using sum_change j h

omit [NeZero p] in
theorem size_change {T : Fin p → Row} {r j : Fin p} (hne : j ≠ r) (hj : T j = 0)
    (R P : Row) :
    retiredSize (update (update T r R) j P) + (T r).card =
      retiredSize T + R.card + P.card := by
  have hr := sum_change r (f := fun i => (T i).card)
    (g := fun i => (update T r R i).card) (fun i h => by rw [update_of_ne h])
  have hp := sum_new j (f := fun i => (update T r R i).card)
    (g := fun i => (update (update T r R) j P i).card)
    (fun i h => by rw [update_of_ne h]) (by rw [update_of_ne hne,hj,Multiset.card_zero])
  simp only [update_self] at hr hp
  unfold retiredSize
  rw [hp,add_right_comm,hr]

theorem budget_step {K n m m' r r' R P b : ℕ} (hn : 1 ≤ n) (h : K + n*m ≤ r)
    (he : m = R+b) (hc : r'+m = r+R+P) (ha : m' ≤ P) (hb : m' ≤ R) :
    K + (n-1)*b + (n+1)*m' ≤ r' := by
  rw [he,Nat.mul_add] at h
  have h1 := Nat.mul_le_mul_left n hb
  have h2 : (n-1)*b+b = n*b := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]
  rw [Nat.succ_mul]
  omega

end Unity.MiddleScan
end
