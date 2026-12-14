import UniformCount.DoubleMinorBase

/-!
Exchange of determining coordinates inside the support of a specified word.
Two words give distinct exchanges if the second vanishes on the first slot.
-/

namespace UniformCount.DoubleMinor

open Module
open scoped Classical

noncomputable section

local notation "𝔽" => ZMod 2

variable {ι : Type} [Fintype ι]
variable {V : Submodule 𝔽 (ι → 𝔽)} {B I J D : Finset ι}

theorem Determines.exchange (hB : Determines V B) {x : ι → 𝔽} (hx : x ∈ V)
    {a : ι} (ha : x a ≠ 0) :
    ∃ i ∈ B, x i ≠ 0 ∧ Determines V (insert a (B.erase i)) := by
  let supp (y : ι → 𝔽) := B.filter (fun i => y i ≠ 0)
  let choices := Finset.univ.filter (fun y : ι → 𝔽 =>
    y ∈ V ∧ y a ≠ 0 ∧ ∀ j ∈ B, x j = 0 → y j = 0)
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image choices (fun y => (supp y).card)
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, ha, fun _ _ h => h⟩⟩
  obtain ⟨hyV, hya, hxy⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨i, hi, hyi⟩ : ∃ i ∈ B, y i ≠ 0 := by
    by_contra! hempty
    exact hya (congrFun (hB y hyV hempty) a)
  refine ⟨i, hi, mt (hxy i hi) hyi, ?_⟩
  intro z hz hzero
  have hza := hzero a (Finset.mem_insert_self _ _)
  have hrest (j : ι) (hj : j ∈ B) (hji : j ≠ i) : z j = 0 :=
    hzero j (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hji, hj⟩))
  by_cases hzi : z i = 0
  · apply hB _ hz
    intro j hj
    by_cases hji : j = i
    · exact hji.symm ▸ hzi
    exact hrest j hj hji
  have kill : (y - z) i = 0 := sub_eq_zero.mpr ((bit_one _ hyi).trans (bit_one _ hzi).symm)
  have hkeep : y - z ∈ choices := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.sub_mem hyV hz, ?_, ?_⟩
    · simpa only [Pi.sub_apply, hza, sub_zero] using hya
    · intro j hj hj0
      by_cases hji : j = i
      · exact hji.symm ▸ kill
      rw [Pi.sub_apply, hxy j hj hj0, hrest j hj hji, sub_zero]
  have smaller : supp (y - z) ⊂ supp y := by
    constructor
    · intro j hj
      obtain ⟨hjB, hj0⟩ := Finset.mem_filter.mp hj
      have hji : j ≠ i := by
        intro he
        exact hj0 (he.symm ▸ kill)
      rw [Pi.sub_apply, hrest j hjB hji, sub_zero] at hj0
      exact Finset.mem_filter.mpr ⟨hjB, hj0⟩
    · intro hback
      exact (Finset.mem_filter.mp (hback (Finset.mem_filter.mpr ⟨hi, hyi⟩))).2 kill
  exact False.elim ((not_lt_of_ge (hmin _ hkeep)) (Finset.card_lt_card smaller))

omit [Fintype ι] in
theorem separate {W : Submodule 𝔽 (ι → 𝔽)} {a i : ι}
    {x : ι → 𝔽} (hx : x ∈ W) (ha : x a ≠ 0)
    (hneq : ¬ ∀ y ∈ W, y a = y i) :
    ∃ y ∈ W, y a ≠ 0 ∧ y i = 0 := by
  by_cases hxi : x i = 0
  · exact ⟨x, hx, ha, hxi⟩
  push Not at hneq
  obtain ⟨z, hz, hzai⟩ := hneq
  by_cases hzi : z i = 0
  · exact ⟨z, hz, fun h => hzai (h.trans hzi.symm), hzi⟩
  have hza : z a = 0 := by
    by_contra h
    exact hzai ((bit_one _ h).trans (bit_one _ hzi).symm)
  refine ⟨x - z, W.sub_mem hx hz, ?_, ?_⟩
  · simpa only [Pi.sub_apply, hza, sub_zero] using ha
  · exact sub_eq_zero.mpr ((bit_one _ hxi).trans (bit_one _ hzi).symm)

theorem replace_on_vanish (hA : Determines V ((B \ I) ∪ D)) {x : ι → 𝔽}
    (hx : x ∈ vanish V (I ∪ J ∪ D)) {a : ι} (ha : x a ≠ 0) :
    ∃ i ∈ B, i ∉ I ∧ i ∉ J ∧ x i ≠ 0 ∧ Determines V ((B \ insert i I) ∪ insert a D) := by
  obtain ⟨hxV, hx0⟩ := mem_vanish.mp hx
  obtain ⟨i, hi, hxi, hdet⟩ := hA.exchange hxV ha
  have hout : i ∉ I ∪ J ∪ D := fun hm => hxi (hx0 i hm)
  simp only [Finset.mem_union, not_or] at hout
  have hiB : i ∈ B := (Finset.mem_sdiff.mp ((Finset.mem_union.mp hi).resolve_right hout.2)).1
  refine ⟨i, hiB, hout.1.1, hout.1.2, hxi, ?_⟩
  apply Eq.mp (congrArg (Determines V) ?_) hdet
  ext j
  by_cases he : j = i
  · subst j
    simp [hout.2]
  simp [he]

omit [Fintype ι] in
theorem Valid.extend (h : Valid V B I J D) {a i j : ι}
    (ha : a ∉ D) (hi : i ∈ B) (hiI : i ∉ I) (hiJ : i ∉ J)
    (hj : j ∈ B) (hjJ : j ∉ J) (hjI : j ∉ I) (hne : i ≠ j)
    (hL : Determines V ((B \ insert i I) ∪ insert a D))
    (hR : Determines V ((B \ insert j J) ∪ insert a D)) :
    Valid V B (insert i I) (insert j J) (insert a D) := by
  refine ⟨Finset.insert_subset hi h.left_sub, Finset.insert_subset hj h.right_sub,
    ?_, ?_, ?_, hL, hR⟩
  · apply Finset.disjoint_left.mpr
    intro k hk hk'
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (Finset.mem_insert.mp hk').elim hne hiJ
    rcases Finset.mem_insert.mp hk' with rfl | hk'
    · exact hjI hk
    exact Finset.disjoint_left.mp h.disjoint hk hk'
  · rw [Finset.card_insert_of_notMem hiI, Finset.card_insert_of_notMem ha, h.left_card]
  · rw [Finset.card_insert_of_notMem hjJ, Finset.card_insert_of_notMem ha, h.right_card]

theorem coordinate_reduction (h : Valid V B I J D)
    (hmax : ∀ I' J' D', Valid V B I' J' D' → D'.card ≤ D.card) (a : ι) :
    (∀ x ∈ vanish V (I ∪ J ∪ D), x a = 0) ∨
      ∃ i ∈ B, ∀ x ∈ vanish V (I ∪ J ∪ D), x a = x i := by
  by_cases hzero : ∀ x ∈ vanish V (I ∪ J ∪ D), x a = 0
  · exact Or.inl hzero
  push Not at hzero
  obtain ⟨x, hx, hxa⟩ := hzero
  have ha : a ∉ D := fun hm => hxa ((mem_vanish.mp hx).2 a (Finset.mem_union_right _ hm))
  obtain ⟨i, hi, hiI, hiJ, hxi, hL⟩ := replace_on_vanish h.left hx hxa
  refine Or.inr ⟨i, hi, ?_⟩
  by_contra hneq
  obtain ⟨y, hy, hya, hyi⟩ := separate hx hxa hneq
  rw [Finset.union_comm I J] at hy
  obtain ⟨j, hj, hjJ, hjI, hyj, hR⟩ := replace_on_vanish h.right hy hya
  have hne : i ≠ j := fun he => hyj (he ▸ hyi)
  have bad := hmax _ _ _ (h.extend ha hi hiI hiJ hj hjJ hjI hne hL hR)
  rw [Finset.card_insert_of_notMem ha] at bad
  omega

end

end UniformCount.DoubleMinor
