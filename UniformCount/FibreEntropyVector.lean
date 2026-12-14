import UniformCount.FibreEntropyBits
import UniformCount.FiniteEntropyCode

/-! Entropy of coordinatewise ordinary sums of two independent bit vectors. -/

namespace UniformCount.Fibre
noncomputable section
open scoped Classical

variable {Ω Γ ι α β : Type}

/-- Coordinates already observed. -/
def observe (k : Finset ι) (u : Ω → ι → α) (w : Ω) : k → α := fun i => u w i

theorem ent_observe_empty (s : Finset Ω) (u : Ω → ι → α) :
    ent s (observe ∅ u) = 0 := by
  apply ent_eq_zero_of_constant
  intro w _ z _
  funext i
  exact False.elim (Finset.notMem_empty _ i.property)

theorem ent_observe_all [Fintype ι] (s : Finset Ω) (u : Ω → ι → α) :
    ent s (observe Finset.univ u) = ent s u := by
  apply ent_eq_of_iff
  intro w _ z _
  constructor
  · intro h
    funext i
    exact congrFun h ⟨i, Finset.mem_univ _⟩
  · intro h
    funext i
    exact congrFun h i

theorem ent_observe_insert [DecidableEq ι] (s : Finset Ω) (u : Ω → ι → α)
    (i : ι) (k : Finset ι) :
    ent s (observe (insert i k) u) =
      ent s (observe k u) + cond s (fun w => u w i) (observe k u) := by
  rw [← ent_pair]
  apply ent_eq_of_iff
  intro w _ z _
  constructor
  · intro h
    refine Prod.ext (congrFun h ⟨i, Finset.mem_insert_self i k⟩) ?_
    funext j
    exact congrFun h ⟨j, Finset.mem_insert_of_mem j.property⟩
  · intro h
    funext j
    rcases j with ⟨j, hj⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩

/-- The sum takes values in natural numbers, so there is no cancellation modulo two. -/
def vectorSum (u : Ω → ι → Bool) (v : Γ → ι → Bool) (p : Ω × Γ) (i : ι) : ℕ :=
  bitSum (fun w => u w i) (fun z => v z i) p

theorem conditional_bits {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty) (ht : t.Nonempty)
    (u : Ω → Bool) (v : Γ → Bool) (x : Ω → α) (y : Γ → β) :
    3 / 4 * (cond s u x + cond t v y) ≤
      cond (s ×ˢ t) (bitSum u v) (fun p => (x p.1, y p.2)) := by
  rw [cond_eq_mean, cond_eq_mean, cond_eq_mean, mean_product]
  have h := mean_mono (s := s) (f := fun w =>
      mean t (fun z => 3 / 4 * (ent (cell s x w) u + ent (cell t y z) v)))
    (g := fun w => mean t (fun z =>
      ent (cell (s ×ˢ t) (fun p => (x p.1, y p.2)) (w, z)) (bitSum u v))) (by
        intro w hw
        apply mean_mono
        intro z hz
        rw [cell_product]
        exact sum_lower (cell_nonempty x hw) (cell_nonempty y hz) u v)
  simp only [mean_const_mul, mean_add, mean_const hs, mean_const ht] at h
  exact h

theorem vector_step {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty) (ht : t.Nonempty)
    (u : Ω → ι → Bool) (v : Γ → ι → Bool) (i : ι) (k : Finset ι) :
    3 / 4 * (cond s (fun w => u w i) (observe k u) +
      cond t (fun z => v z i) (observe k v)) ≤
    cond (s ×ˢ t) (fun p => vectorSum u v p i) (observe k (vectorSum u v)) := by
  apply (conditional_bits hs ht (fun w => u w i) (fun z => v z i)
    (observe k u) (observe k v)).trans
  apply cond_anti_of_factors
  intro p _ q _ h
  funext j
  have hu : u p.1 j = u q.1 j := congrFun (congrArg Prod.fst h) j
  have hv : v p.2 j = v q.2 j := congrFun (congrArg Prod.snd h) j
  simp only [observe, vectorSum, bitSum, hu, hv]

/-- Each vector may have arbitrary internal dependence.  The two vectors live
on independent samples, and this remains true after conditioning on the two
lists of previously observed bits. -/
theorem vector_lower [Fintype ι] {s : Finset Ω} {t : Finset Γ}
    (hs : s.Nonempty) (ht : t.Nonempty) (u : Ω → ι → Bool) (v : Γ → ι → Bool) :
    3 / 4 * (ent s u + ent t v) ≤ ent (s ×ˢ t) (vectorSum u v) := by
  suffices h : ∀ k : Finset ι,
      3 / 4 * (ent s (observe k u) + ent t (observe k v)) ≤
      ent (s ×ˢ t) (observe k (vectorSum u v)) by
    simpa only [ent_observe_all] using h Finset.univ
  intro k
  induction k using Finset.induction_on with
  | empty => simp [ent_observe_empty]
  | @insert i k _ ih =>
    rw [ent_observe_insert, ent_observe_insert, ent_observe_insert]
    linarith only [ih, vector_step hs ht u v i k]

theorem vector_upper [Fintype ι] {s : Finset Ω} {t : Finset Γ}
    (hs : s.Nonempty) (ht : t.Nonempty) (u : Ω → ι → Bool) (v : Γ → ι → Bool)
    (hv : ∀ i, (hits t (fun z => v z i) false).card = (hits t (fun z => v z i) true).card) :
    ent (s ×ˢ t) (vectorSum u v) ≤ 3 / 2 * (Fintype.card ι : ℝ) := by
  suffices h : ∀ k : Finset ι, ent (s ×ˢ t) (observe k (vectorSum u v)) ≤ 3 / 2 * k.card by
    simpa only [ent_observe_all, Finset.card_univ] using h Finset.univ
  intro k
  induction k using Finset.induction_on with
  | empty => simp [ent_observe_empty]
  | @insert i k hi ih =>
    rw [ent_observe_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hh : cond (s ×ˢ t) (fun p => vectorSum u v p i) (observe k (vectorSum u v)) ≤ 3 / 2 :=
      (cond_le_ent _ _ _).trans (sum_upper hs ht (fun w => u w i) (fun z => v z i) (hv i))
    linarith only [ih, hh]

end
end UniformCount.Fibre
