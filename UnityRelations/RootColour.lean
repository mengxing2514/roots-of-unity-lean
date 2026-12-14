module

public import UnityRelations.FiniteColour
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# From prescribed sums to a colouring of all complex roots of unity

A signed cancellation is reduced to an inclusion-minimal support.  After
normalising one sign and erasing its vertex, the remaining signed values
form a multiset without any nonempty zero subsum.  Repetitions in that
multiset are allowed.
-/

namespace Unity.RootColour

/-- The complex roots of unity, with no bound on the order. -/
def IsRoot (z : ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = 1

theorem IsRoot.ne_zero {z : ℂ} (hz : IsRoot z) : z ≠ 0 := by
  obtain ⟨n, hn, he⟩ := hz
  rintro rfl
  rw [zero_pow hn.ne'] at he
  exact zero_ne_one he

theorem IsRoot.neg {z : ℂ} (hz : IsRoot z) : IsRoot (-z) := by
  obtain ⟨n, hn, he⟩ := hz
  refine ⟨n + n, Nat.add_pos_left hn n, ?_⟩
  have heven : Even (n + n) := ⟨n, rfl⟩
  rw [heven.neg_pow, pow_add, he, one_mul]

/-- All multisets of a prescribed length and sum having no zero subsum. -/
def sumFibre (β : ℂ) (n : ℕ) : Set (Multiset ℂ) :=
  {m | m.card = n ∧ (∀ x ∈ m, IsRoot x) ∧ m.sum = β ∧
    ∀ a : Multiset ℂ, a ≤ m → a ≠ 0 → a.sum ≠ 0}

/-- The quantitative input on prescribed sums. -/
def CountBound (C : ℕ) : Prop :=
  ∀ (β : ℂ) (n : ℕ), (sumFibre β n).Finite ∧ (sumFibre β n).ncard ≤ C ^ n

theorem CountBound.one_le {C : ℕ} (hc : CountBound C) : 1 ≤ C := by
  obtain ⟨hf, hb⟩ := hc 1 1
  have hn : (sumFibre 1 1).Nonempty := by
    refine ⟨{1}, by simp, ?_, by simp, ?_⟩
    · intro x hx
      rw [Multiset.mem_singleton] at hx
      exact ⟨1, Nat.one_pos, by simp [hx]⟩
    · intro a ha ha0
      rcases Multiset.le_singleton.mp ha with h | h
      · exact (ha0 h).elim
      · simp [h]
  rw [pow_one] at hb
  exact (Set.ncard_pos hf |>.mpr hn).trans_le hb

/-- A sign may be chosen separately at each point. -/
def Signs (f : ℂ → ℂ) : Prop := ∀ x, f x = x ∨ f x = -x

def Bad (e : Finset ℂ) : Prop :=
  e.Nonempty ∧ (∀ x ∈ e, IsRoot x) ∧
    ∃ f : ℂ → ℂ, Signs f ∧ (∑ x ∈ e, f x) = 0

/-- Minimality refers to the unsigned support, even if the signs change. -/
def edges : Set (Finset ℂ) :=
  {e | Bad e ∧ ∀ a : Finset ℂ, a ⊂ e → ¬ Bad a}

theorem edge_size (e : Finset ℂ) (he : e ∈ edges) : 2 ≤ e.card := by
  obtain ⟨⟨hne, hroot, f, hf, hz⟩, _⟩ := he
  have hpos := Finset.card_pos.mpr hne
  by_contra h
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show e.card = 1 by omega)
  have hx := (hroot x (Finset.mem_singleton_self x)).ne_zero
  rw [Finset.sum_singleton] at hz
  rcases hf x with hfx | hfx <;> simp [hfx, hx] at hz

theorem contains_edge (s : Finset ℂ) (hs : Bad s) : ∃ e ⊆ s, e ∈ edges := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ a : Finset ℂ, a ⊂ s ∧ Bad a
    · obtain ⟨a, ha, hbad⟩ := h
      obtain ⟨e, he, hed⟩ := ih a ha hbad
      exact ⟨e, he.trans ha.1, hed⟩
    · exact ⟨s, Finset.Subset.refl _, hs, fun a ha hb => h ⟨a, ha, hb⟩⟩

theorem normalize_sign {e : Finset ℂ} (he : Bad e) (v : ℂ) :
    ∃ f : ℂ → ℂ, Signs f ∧ f v = v ∧ (∑ x ∈ e, f x) = 0 := by
  obtain ⟨_, _, f, hf, hz⟩ := he
  rcases hf v with hv | hv
  · exact ⟨f, hf, hv, hz⟩
  · refine ⟨fun x => -f x, ?_, by simp [hv], ?_⟩
    · intro x
      rcases hf x with h | h <;> simp [h]
    · rw [Finset.sum_neg_distrib, hz, neg_zero]

/-- A submultiset of a mapped finite set lifts to a subset.  No injectivity
of the sign map is needed. -/
theorem lift_subword (f : ℂ → ℂ) (m : Multiset ℂ) :
    ∀ s : Finset ℂ, m ≤ s.val.map f → ∃ a ⊆ s, a.val.map f = m := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    intro s _
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons x m ih =>
    intro s h
    obtain ⟨q, hq⟩ := Multiset.le_iff_exists_add.mp h
    rw [Multiset.cons_add] at hq
    obtain ⟨y, hy, hxy, hrem⟩ := (Multiset.map_eq_cons f s.val (m + q) x).mpr hq
    have hle : m ≤ (s.erase y).val.map f := by
      rw [Finset.erase_val, hrem]
      exact Multiset.le_add_right _ _
    obtain ⟨a, ha, he⟩ := ih _ hle
    have hya : y ∉ a := fun hmem => Finset.notMem_erase _ _ (ha hmem)
    refine ⟨insert y a, Finset.insert_subset_iff.mpr
      ⟨hy, ha.trans (Finset.erase_subset _ _)⟩, ?_⟩
    rw [Finset.insert_val_of_notMem hya, Multiset.map_cons, hxy, he]

/-- Erasing a prescribed vertex gives a zero-sum-free multiset with
target the negative of that vertex. -/
theorem erase_to_fibre {e : Finset ℂ} (he : e ∈ edges) {v : ℂ} (hv : v ∈ e) :
    ∃ f, Signs f ∧ (e.erase v).val.map f ∈ sumFibre (-v) (e.card - 1) := by
  classical
  obtain ⟨f, hf, hfv, hz⟩ := normalize_sign he.1 v
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.card_map]
    exact Finset.card_erase_of_mem hv
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have hyroot := he.1.2.1 y (Finset.erase_subset v e hy)
    rcases hf y with h | h
    · exact h.symm ▸ hyroot
    · exact h.symm ▸ hyroot.neg
  · have h := Finset.sum_erase_add e f hv
    rw [hfv, hz] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro a ha ha0 hsum
    obtain ⟨t, ht, hword⟩ := lift_subword f a _ ha
    have htne : t.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      exact ha0 (by rw [← hword, h]; simp)
    have hss := Finset.ssubset_of_subset_of_ssubset ht (Finset.erase_ssubset hv)
    apply he.2 t hss
    refine ⟨htne, fun x hx => he.1.2.1 x (hss.1 hx), f, hf, ?_⟩
    rw [Finset.sum_eq_multiset_sum, hword, hsum]

/-- Restoring one occurrence of a signed value has at most two choices.
The induction allows repeated values and discards duplicate supports. -/
theorem restore_supports (m : Multiset ℂ) :
    ∃ A : Finset (Finset ℂ), A.card ≤ 2 ^ m.card ∧
      ∀ (s : Finset ℂ) (f : ℂ → ℂ), Signs f → s.val.map f = m → s ∈ A := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨{∅}, by simp, ?_⟩
    intro s f _ h
    simp [Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp h)]
  | cons x m ih =>
    obtain ⟨A, hA, hcover⟩ := ih
    refine ⟨(A.image (insert x)) ∪ (A.image (insert (-x))), ?_, ?_⟩
    · rw [Multiset.card_cons, pow_succ]
      exact (Finset.card_union_le _ _).trans <|
        (Nat.add_le_add (Finset.card_image_le.trans hA)
          (Finset.card_image_le.trans hA)).trans (by rw [Nat.mul_two])
    · intro s f hf heq
      obtain ⟨y, hy, hxy, hrem⟩ := (Multiset.map_eq_cons f s.val m x).mpr heq
      have hmem : s.erase y ∈ A :=
        hcover _ f hf (by rw [Finset.erase_val, hrem])
      have hchoice : y = x ∨ y = -x := by
        rcases hf y with hy' | hy'
        · exact Or.inl (hy'.symm.trans hxy)
        · exact Or.inr (by rw [← hxy, hy', neg_neg])
      apply Finset.mem_union.mpr
      rcases hchoice with h | h
      · exact Or.inl (Finset.mem_image.mpr ⟨s.erase y, hmem,
          by rw [← h]; exact Finset.insert_erase hy⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨s.erase y, hmem,
          by rw [← h]; exact Finset.insert_erase hy⟩)

/-- The number of minimal signed supports of size j containing a given vertex. -/
theorem degree_bound {C : ℕ} (hc : CountBound C) (v : ℂ) (j : ℕ) :
    {e : Finset ℂ | e ∈ edges ∧ v ∈ e ∧ e.card = j}.Finite ∧
    {e : Finset ℂ | e ∈ edges ∧ v ∈ e ∧ e.card = j}.ncard ≤ (2 * C) ^ (j - 1) := by
  classical
  obtain ⟨hfin, hcount⟩ := hc (-v) (j - 1)
  let words := hfin.toFinset
  let recover : Multiset ℂ → Finset (Finset ℂ) :=
    fun m => (restore_supports m).choose
  let cover := (words.biUnion recover).image (insert v)
  have hsub : {e : Finset ℂ | e ∈ edges ∧ v ∈ e ∧ e.card = j} ⊆
      (cover : Set (Finset ℂ)) := by
    rintro e ⟨he, hv, hj⟩
    obtain ⟨f, hf, hword⟩ := erase_to_fibre he hv
    rw [hj] at hword
    refine Finset.mem_image.mpr ⟨e.erase v, Finset.mem_biUnion.mpr ?_, Finset.insert_erase hv⟩
    exact ⟨(e.erase v).val.map f, hfin.mem_toFinset.mpr hword,
      (restore_supports _).choose_spec.2 _ f hf rfl⟩
  refine ⟨cover.finite_toSet.subset hsub, ?_⟩
  have hwords : words.card ≤ C ^ (j - 1) := by
    rw [Set.ncard_eq_toFinset_card _ hfin] at hcount
    exact hcount
  calc
    _ ≤ (cover : Set (Finset ℂ)).ncard := Set.ncard_le_ncard hsub cover.finite_toSet
    _ = cover.card := Set.ncard_coe_finset _
    _ ≤ (words.biUnion recover).card := Finset.card_image_le
    _ ≤ ∑ m ∈ words, (recover m).card := Finset.card_biUnion_le
    _ ≤ words.card • (2 ^ (j - 1) : ℕ) := by
      apply Finset.sum_le_card_nsmul
      intro m hm
      have hcard : m.card = j - 1 := (hfin.mem_toFinset.mp hm).1
      rw [← hcard]
      exact (restore_supports m).choose_spec.1
    _ ≤ C ^ (j - 1) * 2 ^ (j - 1) := by
      rw [nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_le_mul_right _ hwords
    _ = _ := by rw [Nat.mul_pow, Nat.mul_comm]

/-- Remove the common part of two finite sets with equal sums. -/
theorem bad_of_collision (s t : Finset ℂ)
    (hs : ∀ x ∈ s, IsRoot x) (ht : ∀ x ∈ t, IsRoot x)
    (hst : s ≠ t) (heq : (∑ x ∈ s, x) = ∑ x ∈ t, x) :
    Bad ((s \ t) ∪ (t \ s)) := by
  classical
  have hd : Disjoint (s \ t) (t \ s) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have hsum : (∑ x ∈ s \ t, x) = ∑ x ∈ t \ s, x := by
    have hl := Finset.sum_inter_add_sum_sdiff s t (fun x => x)
    have hr := Finset.sum_inter_add_sum_sdiff t s (fun x => x)
    rw [Finset.inter_comm t s] at hr
    exact add_left_cancel (hl.trans (heq.trans hr.symm))
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    apply hst
    ext x
    constructor
    · intro hx
      by_contra hy
      exact h ⟨x, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hy⟩))⟩
    · intro hx
      by_contra hy
      exact h ⟨x, Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, hy⟩))⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hs x (Finset.mem_sdiff.mp hx).1
    · exact ht x (Finset.mem_sdiff.mp hx).1
  · let f : ℂ → ℂ := fun x => if x ∈ s \ t then x else -x
    refine ⟨f, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ s \ t
      · exact Or.inl (ite_eq_left hx)
      · exact Or.inr (ite_eq_right hx)
    · have hleft : (∑ x ∈ s \ t, f x) = ∑ x ∈ s \ t, x :=
        Finset.sum_congr rfl fun x hx => ite_eq_left hx
      have hright : (∑ x ∈ t \ s, f x) = ∑ x ∈ t \ s, -x :=
        Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.disjoint_left.mp hd.symm hx)
      rw [Finset.sum_union hd, hleft, hright, Finset.sum_neg_distrib, hsum, add_neg_cancel]

/-- A proper colouring of minimal supports separates all finite subset sums. -/
theorem sums_injective {ι : Type*} (colour : ℂ → ι)
    (hproper : ∀ e ∈ edges, ∃ x ∈ e, ∃ y ∈ e, colour x ≠ colour y) (i : ι) :
    Set.InjOn (fun s : Finset ℂ => ∑ x ∈ s, x)
      {s | ∀ x ∈ s, IsRoot x ∧ colour x = i} := by
  intro s hs t ht heq
  by_contra hne
  have hb := bad_of_collision s t (fun x hx => (hs x hx).1) (fun x hx => (ht x hx).1)
    hne heq
  obtain ⟨e, hsub, he⟩ := contains_edge _ hb
  obtain ⟨x, hx, y, hy, hxy⟩ := hproper e he
  have hi : ∀ z ∈ e, colour z = i := by
    intro z hz
    rcases Finset.mem_union.mp (hsub hz) with h | h
    · exact (hs z (Finset.mem_sdiff.mp h).1).2
    · exact (ht z (Finset.mem_sdiff.mp h).1).2
  exact hxy ((hi x hx).trans (hi y hy).symm)

/-- The actual set of complex roots of unity. -/
abbrev Root := {z : ℂ // IsRoot z}

/-- Every colour class consists of complex roots with distinct finite subset sums. -/
theorem finite_root_colouring {C : ℕ} (hc : CountBound C) :
    ∃ colour : Root → Fin (8 * C), ∀ i,
      Set.InjOn (fun s : Finset Root => ∑ x ∈ s, x.val) {s | ∀ x ∈ s, colour x = i} := by
  classical
  have hC := hc.one_le
  rw [show 8 * C = 4 * (2 * C) by omega]
  obtain ⟨colour, hp⟩ := Unity.FiniteColour.exists_colouring edges (2 * C) (by omega)
    edge_size (fun v j _ => degree_bound hc v j)
  refine ⟨fun x => colour x.val, ?_⟩
  intro i s hs t ht heq
  have hlift : ∀ a : Finset Root, (∀ x ∈ a, colour x.val = i) →
      ∀ z ∈ a.image Subtype.val, IsRoot z ∧ colour z = i := by
    intro a ha z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x.property, ha x hx⟩
  apply Finset.image_injective (Subtype.val_injective (p := IsRoot))
  apply sums_injective colour hp i (hlift s hs) (hlift t ht)
  simpa only [Finset.sum_image Subtype.val_injective.injOn] using heq

end Unity.RootColour
