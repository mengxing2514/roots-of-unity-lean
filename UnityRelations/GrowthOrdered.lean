module

public import UnityRelations.GrowthCount
public import UnityRelations.GrowthRotationDefs
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.GroupAction.Quotient
import UnityRelations.MarkedRows

/-!
A multiset can have repeated entries. Its distinct orderings form one orbit
of the permutations of the positions. The stabilizer permutes the copies
of each value separately.
-/

@[expose] public section
noncomputable section

namespace Unity.Growth

open Unity.RootColour Unity.Words Equiv MulAction
open scoped Classical


/-- The multiset of entries of a function on a finite ordinal. -/
def tupleBag {α : Type*} {n : ℕ} (f : Fin n → α) : Multiset α := Finset.univ.val.map f

/-- All distinct orderings of a specified multiset. -/
abbrev Orderings {α : Type*} (n : ℕ) (s : Multiset α) :=
  {f : Fin n → α // tupleBag f = s}

section Permutations

variable {α : Type*} {n : ℕ}

@[simp] theorem tupleBag_card (f : Fin n → α) : (tupleBag f).card = n := by
  rw [tupleBag, Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin]

private theorem bag_reindex {β : Type*} [Fintype β] (e : Fin n ≃ β) (f : β → α) :
    tupleBag (f ∘ e) = Finset.univ.val.map f := by
  have h : Finset.univ.val.map (⇑e) = (Finset.univ : Finset β).val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  rw [tupleBag, ← Multiset.map_map, h]

private theorem realize {s : Multiset α} (hs : s.card = n) : ∃ f : Fin n → α, tupleBag f = s := by
  let e : Fin n ≃ s := Fintype.equivOfCardEq (by simp [hs])
  exact ⟨(fun x : s => (x : α)) ∘ e, (bag_reindex e _).trans (Multiset.map_univ_coe s)⟩

private theorem fiber_count [DecidableEq α] (f : Fin n → α) (x : α) :
    Fintype.card {i // f i = x} = (tupleBag f).count x := by
  rw [tupleBag, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    Fintype.card_subtype]
  simp [eq_comm]

/-- Match corresponding fibers to obtain a permutation of the positions. -/
private theorem orbit_iff [DecidableEq α] (f g : Fin n → α) :
    g ∈ orbit (DomMulAct (Perm (Fin n))) f ↔ tupleBag g = tupleBag f := by
  rw [mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact bag_reindex (DomMulAct.mk.symm σ) f
  · intro h
    let e (x : α) : {i // g i = x} ≃ {i // f i = x} :=
      Fintype.equivOfCardEq (by rw [fiber_count, fiber_count, h])
    let σ : Perm (Fin n) :=
      ((Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight e)).trans
        (Equiv.sigmaFiberEquiv f)
    refine ⟨DomMulAct.mk σ, ?_⟩
    funext i
    exact (e (g i) ⟨i, rfl⟩).property

private theorem stabilizer_size [DecidableEq α] (f : Fin n → α) :
    Nat.card ↥(stabilizer (DomMulAct (Perm (Fin n))) f) =
      ∏ x ∈ (tupleBag f).toFinset, ((tupleBag f).count x).factorial := by
  let e : ↥(stabilizer (DomMulAct (Perm (Fin n))) f) ≃
      {σ : Perm (Fin n) // f ∘ σ = f} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => Iff.rfl)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card']
  simp only [fiber_count, tupleBag, Multiset.toFinset_map, Finset.val_toFinset]

theorem orderings_finite {s : Multiset α} (hs : s.card = n) : Finite (Orderings n s) := by
  obtain ⟨f, rfl⟩ := realize hs
  apply Finite.of_surjective (fun σ : Perm (Fin n) =>
    (⟨f ∘ σ, bag_reindex σ f⟩ : Orderings n (tupleBag f)))
  rintro ⟨g, hg⟩
  obtain ⟨τ, hτ⟩ := mem_orbit_iff.mp ((orbit_iff f g).mpr hg)
  exact ⟨DomMulAct.mk.symm τ, Subtype.ext hτ⟩

/-- The orbit cardinality times the product of the multiplicity factorials. -/
theorem orderings_card [DecidableEq α] {s : Multiset α} (hs : s.card = n) :
    Nat.card (Orderings n s) * (∏ x ∈ s.toFinset, (s.count x).factorial) = n.factorial := by
  obtain ⟨f, rfl⟩ := realize hs
  let e : ↥(orbit (DomMulAct (Perm (Fin n))) f) ≃ Orderings n (tupleBag f) :=
    Equiv.subtypeEquivRight (orbit_iff f)
  rw [← Nat.card_congr e, ← stabilizer_size f, ← Nat.card_prod,
    Nat.card_congr (orbitProdStabilizerEquivGroup _ f),
    Nat.card_congr DomMulAct.mk.symm, Nat.card_perm, Nat.card_fin]

end Permutations

/-- An ordered minimal vanishing sum with its last entry fixed at `1`.
The function records just the first `k-1` entries. -/
abbrev Ordered (k : ℕ) :=
  {z : Fin (k - 1) → ℂ // Minimal (1 ::ₘ tupleBag z)}

def Mone (k : ℕ) : ℕ := Nat.card (Ordered k)

/-- The fixed last entry is one, whereas the words in the generating function
have sum one. Negating the other entries converts between the two conventions. -/
private theorem negated_word {n : ℕ} (z : Fin n → ℂ) :
    Minimal (1 ::ₘ tupleBag z) ↔ tupleBag (-z) ∈ words n := by
  have hscale (f : Fin n → ℂ) :
      tupleBag (-f) = Marked.scale (-1) (tupleBag f) := by
    unfold tupleBag Marked.scale
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => (neg_one_mul (f i)).symm)
  have hroots (f : Fin n → ℂ) (hr : ∀ x ∈ tupleBag f, IsRoot x) :
      ∀ x ∈ tupleBag (-f), IsRoot x := by
    intro x hx
    rw [hscale] at hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    simpa using (hr a ha).neg
  have hfree (f : Fin n → ℂ) (hf : Free (tupleBag f)) : Free (tupleBag (-f)) := by
    rw [hscale]
    exact Marked.scale_free (neg_ne_zero.mpr one_ne_zero) hf
  have hsum (f : Fin n → ℂ) : (tupleBag (-f)).sum = -(tupleBag f).sum := by
    rw [hscale, Marked.scale_sum, neg_one_mul]
  rw [minimal_iff, mem_words, tupleBag_card, and_iff_right rfl]
  constructor
  · rintro ⟨hr, hs, hf⟩
    exact ⟨hroots z hr, by rw [hsum, hs, neg_neg], hfree z hf⟩
  · rintro ⟨hr, hs, hf⟩
    exact ⟨by simpa only [neg_neg] using hroots (-z) hr,
      by simpa only [hs, neg_neg] using hsum (-z),
      by simpa only [neg_neg] using hfree (-z) hf⟩

private def orderingsEquiv (n : ℕ) :
    Ordered (n + 1) ≃ Σ s : ↥(words n), Orderings n s.val := by
  let e : Ordered (n + 1) ≃ {f : Fin n → ℂ // tupleBag f ∈ words n} :=
    Equiv.subtypeEquiv (Equiv.neg _) (negated_word (n := n))
  refine e.trans ?_
  exact
    { toFun := fun f => ⟨⟨tupleBag f.val, f.property⟩, ⟨f.val, rfl⟩⟩
      invFun := fun x => ⟨x.2.val, x.2.property.symm ▸ x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨s, hs⟩, f, hf⟩
        change tupleBag f = s at hf
        subst s
        rfl }

theorem ordered_finite (k : ℕ) : Finite (Ordered k) := by
  have h (n : ℕ) : Finite (Ordered (n + 1)) := by
    have hf (s : ↥(words n)) : Finite (Orderings n s.val) :=
      orderings_finite (mem_words.mp s.property).1
    exact Finite.of_equiv _ (orderingsEquiv n).symm
  cases k with
  | zero => exact h 0
  | succ n => exact h n

private theorem orderings_weight {n : ℕ} {s : Multiset ℂ} (hs : s.card = n) :
    (Nat.card (Orderings n s) : ℝ) = (n.factorial : ℝ) * coeff true s := by
  have hm := congrArg (Nat.cast : ℕ → ℝ) (orderings_card hs)
  rw [Nat.cast_mul, Nat.cast_prod] at hm
  have hp : 0 < ∏ x ∈ s.toFinset, (((s.count x).factorial : ℕ) : ℝ) :=
    Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _
  simp only [coeff, ite_true]
  rw [← hm, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

/-- Counting actual ordered solutions gives the factorial times the weighted
sum of their underlying multisets. -/
theorem ordered_count (n : ℕ) :
    (Mone (n + 1) : ℝ) = (n.factorial : ℝ) * count true n := by
  have hf (s : ↥(words n)) : Finite (Orderings n s.val) :=
    orderings_finite (mem_words.mp s.property).1
  rw [Mone, Nat.card_congr (orderingsEquiv n), Nat.card_sigma, Nat.cast_sum, count,
    Finset.mul_sum, ← Finset.sum_coe_sort (words n)
      (fun s => (n.factorial : ℝ) * coeff true s)]
  apply Finset.sum_congr rfl
  intro s _
  exact orderings_weight (mem_words.mp s.property).1

end Unity.Growth
