module

public import UnityRelations.OrderCap
public import UnityRelations.OrderDescent
public import UnityRelations.PeelWord
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Reducing the uniform counting theorem to a single target

For a word of length k and sum 1, one may restrict the roots to the finite
cyclic group whose order is the product of the primes at most k+1. The converse
direction of the reduction starts with a fixed reference word. At each step
a pivot in that word prescribes the target of the next short representation.
Recording the submultiset from the reference side costs at most two choices
per occurrence. This prevents a factorial loss from partitioning the reference.
-/

namespace Unity.Words

open Unity.RootColour
open scoped Classical

/-- All the words that need to be counted for a given length. -/
def unitWords (k : ℕ) : Set (Multiset ℂ) :=
  {s | s.card = k ∧ OnRoots (cap k) s ∧ s.sum = 1 ∧ Free s}

/-- The finite group reduction is unconditional. -/
theorem unitWords_eq (k : ℕ) : unitWords k = sumFibre 1 k := by
  ext s
  constructor
  · rintro ⟨h, hr, hs, hf⟩
    exact ⟨h, fun z hz => ⟨cap k, cap_pos k, hr z hz⟩, hs, hf⟩
  · rintro ⟨h, hr, hs, hf⟩
    exact ⟨h, h ▸ on_cap lower_order hr hf hs, hs, hf⟩

private theorem words_of_order_finite {n : ℕ} (hn : 0 < n) (k : ℕ) :
    {s : Multiset ℂ | s.card = k ∧ OnRoots n s}.Finite := by
  classical
  induction k with
  | zero =>
    apply (Set.finite_singleton (0 : Multiset ℂ)).subset
    exact fun s hs => Multiset.card_eq_zero.mp hs.1
  | succ k ih =>
    let R := Polynomial.nthRootsFinset n (1 : ℂ)
    apply ((R.finite_toSet.prod ih).image
      (fun p : ℂ × Multiset ℂ => p.1 ::ₘ p.2)).subset
    rintro s ⟨hcard, hr⟩
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (show s ≠ 0 from fun e => by
      rw [e, Multiset.card_zero] at hcard
      omega)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.card_cons] at hcard
    exact ⟨(x,t), ⟨(Polynomial.mem_nthRootsFinset hn (1 : ℂ)).mpr (hr x hx),
      Nat.succ.inj hcard, fun z hz => hr z (Multiset.mem_cons_of_mem hz)⟩, rfl⟩

theorem unitWords_finite (k : ℕ) : (unitWords k).Finite :=
  (words_of_order_finite (cap_pos k) k).subset (fun _ hs => ⟨hs.1, hs.2.1⟩)

/-- An upper bound for the single finite problem at each length. -/
def UnitBound (C : ℕ) : Prop :=
  ∀ k : ℕ, (unitWords k).ncard ≤ C ^ k

private theorem cover_of_root {C : ℕ} (hc : UnitBound C) {x : ℂ} (hx : IsRoot x)
    (j : ℕ) : ∃ A : Finset (Multiset ℂ), A.card ≤ C ^ j ∧
      (∀ v ∈ A, v.card = j) ∧ ∀ v ∈ sumFibre x j, v ∈ A := by
  have hj := And.intro (unitWords_finite j) (hc j)
  rw [unitWords_eq] at hj
  obtain ⟨hf, hn⟩ := hj
  obtain ⟨A, hA, hsub⟩ := scaled_cover hx j hf.toFinset
    (fun v hv => hf.mem_toFinset.mpr hv)
  rw [Set.ncard_eq_toFinset_card _ hf] at hn
  refine ⟨A.filter (fun v => v.card = j), ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (hA.trans hn)
  · exact fun v hv => (Finset.mem_filter.mp hv).2
  · exact fun v hv => Finset.mem_filter.mpr ⟨hsub v hv, hv.1⟩

private theorem card_union {ι α : Type*} [DecidableEq α] (A : Finset ι)
    (f : ι → Finset α) (N : ℕ) (hf : ∀ v ∈ A, (f v).card ≤ N) :
    (A.biUnion f).card ≤ A.card * N := by
  apply Finset.card_biUnion_le.trans
  simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul A _ N hf

/-- Count all possible lengths of the next block, with the remaining budget. -/
private theorem length_sum (a m : ℕ) :
    (∑ j ∈ Finset.range (m+1), a^j * (a+1)^(m-j)) ≤ (a+1)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h : (∑ j ∈ Finset.range (m+1), a^(j+1) * (a+1)^(m+1-(j+1))) =
        a * ∑ j ∈ Finset.range (m+1), a^j * (a+1)^(m-j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
    rw [h, pow_zero, one_mul, Nat.sub_zero, pow_succ' (a+1) (m+1), add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a ih) _

private theorem same_sum_cover {C : ℕ} (hc : UnitBound C) (m : ℕ)
    (b : Multiset ℂ) (hb : ∀ z ∈ b, IsRoot z) :
    ∃ T : Finset (Multiset ℂ), T.card ≤ (2*C+1)^m ∧
      ∀ s : Multiset ℂ, (∀ z ∈ s, IsRoot z) → Free s → s.sum = b.sum →
        s.card + b.card ≤ m → s ∈ T := by
  induction m using Nat.strong_induction_on generalizing b with
  | ind m ih =>
    by_cases h0 : b = 0
    · subst b
      refine ⟨{0}, by simpa only [Finset.card_singleton] using
        (one_le_pow₀ (show 1 ≤ 2*C+1 by omega) (n := m)), ?_⟩
      intro s _ hf he _
      exact Finset.mem_singleton.mpr (by
        by_contra hne
        exact hf _ le_rfl hne (he.trans Multiset.sum_zero))
    obtain ⟨x, hxb⟩ := Multiset.exists_mem_of_ne_zero h0
    obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hxb
    have hx := hb x (Multiset.mem_cons_self ..)
    have hb' : ∀ z ∈ b, IsRoot z := fun z hz => hb z (Multiset.mem_cons_of_mem hz)
    cases m with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      intro s _ _ _ h
      rw [Multiset.card_cons] at h
      omega
    | succ m =>
      let K := 2*C+1
      choose A hA hlen hcov using cover_of_root hc hx
      have rem (j : ℕ) (t : Multiset ℂ) :=
        ih (m-j) (by omega) (b - t.map Neg.neg)
          (fun z hz => hb' z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz))
      choose R hR hRcov using rem
      let part (j : ℕ) (v t : Multiset ℂ) :=
        (R j t).image (fun s' => (v - t) + s')
      let block (j : ℕ) (v : Multiset ℂ) := v.powerset.toFinset.biUnion (part j v)
      let layer (j : ℕ) := (A j).biUnion (block j)
      refine ⟨(Finset.range (m+1)).biUnion layer, ?_, ?_⟩
      · refine Finset.card_biUnion_le.trans (le_trans ?_ (length_sum (2*C) m))
        apply Finset.sum_le_sum
        intro j _
        have hblock (v) (hv : v ∈ A j) :
            (block j v).card ≤ 2^j * K^(m-j) := by
          have hp : v.powerset.toFinset.card ≤ 2^j := by
            exact v.powerset.toFinset_card_le.trans (by rw [Multiset.card_powerset, hlen j v hv])
          exact (card_union _ (part j v) (K^(m-j)) (fun t _ =>
            Finset.card_image_le.trans (hR j t))).trans (Nat.mul_le_mul_right _ hp)
        refine (card_union _ _ _ hblock).trans ?_
        rw [Nat.mul_pow, mul_comm (2^j) (C^j), mul_assoc (C^j) (2^j)]
        exact Nat.mul_le_mul_right _ (hA j)
      · intro s hs hf he hbudget
        rw [Multiset.sum_cons] at he
        rw [Multiset.card_cons] at hbudget
        obtain ⟨v,t,s',hv,ht,heq,hsum,hcard⟩ := peel_word hb' hs he
        have sub : s' ≤ s := heq.symm ▸ Multiset.le_add_left _ _
        have mem : s' ∈ R v.card t :=
          hRcov v.card t s' (fun z hz => hs z (Multiset.mem_of_le sub hz))
            (fun a ha => hf a (ha.trans sub)) hsum (by omega)
        exact Finset.mem_biUnion.mpr ⟨v.card, Finset.mem_range.mpr (by omega),
          Finset.mem_biUnion.mpr ⟨v, hcov _ _ hv,
            Finset.mem_biUnion.mpr ⟨t, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ht),
              Finset.mem_image.mpr ⟨s', mem, heq.symm⟩⟩⟩⟩

/-- A uniform exponential bound for sum one implies the estimate for every
complex target. The new base depends only on the original base. -/
theorem unit_to_all {C : ℕ} (hc : UnitBound C) : CountBound ((2*C+1)^2) := by
  intro β n
  by_cases h : (sumFibre β n).Nonempty
  · obtain ⟨b,hb,hr,hs,_⟩ := h
    obtain ⟨T,hT,hcover⟩ := same_sum_cover hc (2*n) b hr
    have sub : sumFibre β n ⊆ (T : Set (Multiset ℂ)) := by
      rintro s ⟨hcard,hroot,hsum,hf⟩
      exact hcover s hroot hf (hsum.trans hs.symm) (by omega)
    refine ⟨T.finite_toSet.subset sub, (Set.ncard_le_ncard sub T.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset, ← pow_mul]
    exact hT
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

/-- Equivalence at exponential scale. There are no analytic hypotheses here. -/
theorem unit_iff_uniform : (∃ C, UnitBound C) ↔ ∃ C, CountBound C := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨_, unit_to_all h⟩
  · rintro ⟨C, h⟩
    refine ⟨C, fun k => ?_⟩
    rw [unitWords_eq]
    exact (h 1 k).2

theorem unit_to_colouring {C : ℕ} (hc : UnitBound C) :
    ∃ colour : Root → Fin (8 * ((2*C+1)^2)), ∀ i,
      Set.InjOn (fun s : Finset Root => ∑ x ∈ s, x.val) {s | ∀ x ∈ s, colour x = i} :=
  finite_root_colouring (unit_to_all hc)

end Unity.Words
