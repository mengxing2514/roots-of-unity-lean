module

public import UnityRelations.SingleTarget
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Positivity

/-!
## The two counting measures in Section 6

The same substitution argument will work for the counting measure and for the
measure that divides by the factorial of each multiplicity.  The sample spaces
are the actual finite fibres of complex multisets, with no choice of order.
-/

@[expose] public section
noncomputable section

namespace Unity.Growth

open Unity.RootColour Unity.Words
open scoped Classical

/-- All length `n` representations of one without a nonempty zero subsum. -/
def words (n : ℕ) : Finset (Multiset ℂ) := (unitWords_finite n).toFinset

theorem mem_words {s : Multiset ℂ} {n : ℕ} :
    s ∈ words n ↔ s.card = n ∧ (∀ z ∈ s, IsRoot z) ∧ s.sum = 1 ∧ Free s := by
  rw [words, Set.Finite.mem_toFinset, unitWords_eq]
  rfl

/-- `false` counts each word once.  `true` gives the factorial weights. -/
def coeff (weighted : Bool) (s : Multiset ℂ) : ℝ :=
  if weighted then (∏ z ∈ s.toFinset, ((s.count z).factorial : ℝ))⁻¹ else 1

def count (weighted : Bool) (n : ℕ) : ℝ :=
  ∑ s ∈ words n, coeff weighted s

@[simp] theorem coeff_false (s : Multiset ℂ) : coeff false s = 1 := rfl

@[simp] theorem coeff_nodup (w : Bool) {s : Multiset ℂ} (h : s.Nodup) :
    coeff w s = 1 := by
  have e : (∏ z ∈ s.toFinset, ((s.count z).factorial : ℝ)) = 1 :=
    Finset.prod_eq_one fun z hz => by
      rw [Multiset.count_eq_one_of_mem h (Multiset.mem_toFinset.mp hz)]
      simp
  simp [coeff, e]

theorem coeff_pos (w : Bool) (s : Multiset ℂ) : 0 < coeff w s := by
  cases w
  · simp
  · apply inv_pos.mpr
    exact Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem coeff_le_one (w : Bool) (s : Multiset ℂ) : coeff w s ≤ 1 := by
  cases w
  · exact le_rfl
  · apply inv_le_one_of_one_le₀
    apply Finset.one_le_prod₀
    intro z _
    exact Nat.one_le_cast.mpr (Nat.factorial_pos _)

theorem count_nonneg (w : Bool) (n : ℕ) : 0 ≤ count w n :=
  Finset.sum_nonneg fun s _ => (coeff_pos w s).le

theorem count_false_eq (n : ℕ) : count false n = ((unitWords n).ncard : ℝ) := by
  rw [Set.ncard_eq_toFinset_card _ (unitWords_finite n)]
  simp [count, words]

theorem count_le_unweighted (w : Bool) (n : ℕ) : count w n ≤ count false n :=
  Finset.sum_le_sum fun s _ => coeff_le_one w s

theorem count_le_pow {C : ℕ} (hu : UnitBound C) (w : Bool) (n : ℕ) :
    count w n ≤ (C : ℝ) ^ n := by
  apply (count_le_unweighted w n).trans
  rw [count_false_eq, ← Nat.cast_pow]
  exact Nat.cast_le.mpr (hu n)

theorem count_one_le (w : Bool) : count w 1 ≤ 1 := by
  apply (count_le_unweighted w _).trans
  have h : words 1 ⊆ ({({1} : Multiset ℂ)} : Finset (Multiset ℂ)) := by
    intro s hs
    obtain ⟨hc, _, he, _⟩ := mem_words.mp hs
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hc
    simp only [Multiset.sum_singleton] at he
    simp [he]
  have hcard := Finset.card_le_card h
  simp only [Finset.card_singleton] at hcard
  simpa [count] using (Nat.cast_le.mpr hcard : ((words 1).card : ℝ) ≤ (1 : ℕ))

theorem coeff_map (w : Bool) {f : ℂ → ℂ} (hf : Function.Injective f) (s : Multiset ℂ) :
    coeff w (s.map f) = coeff w s := by
  cases w
  · rfl
  · simp only [coeff, ite_true, Multiset.toFinset_map, Finset.prod_image hf.injOn,
      Multiset.count_map_eq_count' f s hf]

theorem coeff_add (w : Bool) {s t : Multiset ℂ}
    (hd : ∀ z ∈ s, z ∉ t) : coeff w (s+t) = coeff w s * coeff w t := by
  classical
  cases w
  · simp
  have h : Disjoint s.toFinset t.toFinset := Finset.disjoint_left.mpr
    fun z hs ht => hd z (Multiset.mem_toFinset.mp hs) (Multiset.mem_toFinset.mp ht)
  simp only [coeff, ite_true, Multiset.toFinset_add, Finset.prod_union h, mul_inv]
  congr 2
  · refine Finset.prod_congr rfl fun z hz => ?_
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr (hd _ (Multiset.mem_toFinset.mp hz)),
      add_zero]
  · refine Finset.prod_congr rfl fun z hz => ?_
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr
      (show z ∉ s from fun hs => hd _ hs (Multiset.mem_toFinset.mp hz)), zero_add]

theorem coeff_sum {ι : Type*} (w : Bool) (I : Finset ι) (f : ι → Multiset ℂ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z ∈ f i, z ∉ f j) :
    coeff w (∑ i ∈ I, f i) = ∏ i ∈ I, coeff w (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, coeff_add, ih]
    · intro k hk j hj
      exact hd _ (Finset.mem_insert_of_mem hk) _ (Finset.mem_insert_of_mem hj)
    · intro z hz hmem
      obtain ⟨j, hj, hjz⟩ := Multiset.mem_sum.mp hmem
      exact hd i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
        (fun he => hi (he ▸ hj)) z hz hjz

end Unity.Growth
